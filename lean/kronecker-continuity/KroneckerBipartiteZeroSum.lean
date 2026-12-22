import KroneckerManuscriptArrowOperators
import KroneckerBipartiteQuiverBlock

/-!
# Zero-sum spaces for bipartite representations

Manuscript references include Definition 7.29.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
open KroneckerManuscriptQuiverDefinitions
attribute [local instance] Classical.propDecidable Classical.decEq

namespace KroneckerManuscriptQuiverDefinitions.Quiver.Bipartition
open KroneckerReflectionKernel
variable {Q : Quiver} [Fintype Q.Edge] (B : Q.Bipartition)

/-- Finite complex spaces bundled to allow a dependent choice at each vertex. -/
structure Fiber where
  carrier : Type
  [group : AddCommGroup carrier]
  [moduleSpace : Module ℂ carrier]
  [finite : FiniteDimensional ℂ carrier]

attribute [instance] Fiber.group Fiber.moduleSpace Fiber.finite

def identify {X Y : Fiber} (h : X = Y) : X.carrier ≃ₗ[ℂ] Y.carrier := by
  subst Y
  exact LinearEquiv.refl _ _

/-- Definition 7.29(1). The outgoing arrows at v, which are all incident arrows when v is a source. -/
abbrev outgoing (Q : Quiver) (v : Q.Vert) := {a : Q.Edge // Q.source a = v}

/-- Definition 7.29(1). The zero-sum kernel at a source and the complex line at a sink. -/
def zsFiber (v : Q.Vert) : Fiber :=
  if v ∈ B.sources then ⟨Kernel (outgoing Q v)⟩ else ⟨ℂ⟩

def atSource (v : Q.Vert) (hv : v ∈ B.sources) :
    (B.zsFiber v).carrier ≃ₗ[ℂ] Kernel (outgoing Q v) :=
  identify (Y:=⟨Kernel (outgoing Q v)⟩) (ite_eq_left hv)

def atSink (v : Q.Vert) (hv : v ∈ B.sinks) :
    (B.zsFiber v).carrier ≃ₗ[ℂ] ℂ :=
  identify (Y:=⟨ℂ⟩) (ite_eq_right (fun h => Set.disjoint_left.mp B.disjoint h hv))

/-- Definition 7.29. Outgoing coordinates are arrows, including parallel arrows. -/
def ZS : Representation Q where
  Space v := (B.zsFiber v).carrier
  arrow e := (B.atSink _ (B.target_mem e)).symm.toLinearMap.comp
    ((projection (ι:=outgoing Q (Q.source e)) ⟨e,rfl⟩).comp
      (B.atSource _ (B.source_mem e)).toLinearMap)

theorem zs_projection (e : Q.Edge) (x : B.ZS.Space (Q.source e)) :
    B.atSink _ (B.target_mem e) (B.ZS.arrow e x) =
      (B.atSource _ (B.source_mem e) x).val ⟨e,rfl⟩ := by
  exact (B.atSink _ (B.target_mem e)).apply_symm_apply _

theorem zs_zero_sum (v : Q.Vert) (hv : v ∈ B.sources) (x : B.ZS.Space v) :
    ∑ a : outgoing Q v, (B.atSource v hv x).val a = 0 :=
  (B.atSource v hv x).property

open KroneckerReflectionReindexing

/-- Fix the outgoing-arrow enumeration before specializing the quiver. -/
def reindex {I : Type} [Fintype I] (v : Q.Vert) (e : I ≃ outgoing Q v) :
    Kernel I ≃ₗ[ℂ] Kernel (outgoing Q v) := kernelEquiv e

theorem reindex_apply {I : Type} [Fintype I] (v : Q.Vert) (e : I ≃ outgoing Q v)
    (i : I) (z : Kernel I) : (reindex v e z).val (e i) = z.val i :=
  kernel_equiv_projection e i z

end KroneckerManuscriptQuiverDefinitions.Quiver.Bipartition

namespace KroneckerManuscriptQuiverDefinitions.Graph.ColoredSourceTrivalentTree
open KroneckerReflectionReindexing
variable (T : ColoredSourceTrivalentTree)

def outgoingArrows (s : T.InternalSink) :
    {i // T.incidence i s.val} ≃ Quiver.Bipartition.outgoing T.Q.1 (.inl s) := by
  let f : {i // T.incidence i s.val} → Quiver.Bipartition.outgoing T.Q.1 (.inl s) :=
    fun i => ⟨⟨(s,i.val),i.property⟩,rfl⟩
  refine Equiv.ofBijective f ⟨fun a b h => Subtype.ext (congrArg (fun e => e.val.val.2) h),?_⟩
  rintro ⟨⟨⟨u,i⟩,h⟩,he⟩
  have hu : u = s := Sum.inl.inj he
  subst u
  exact ⟨⟨i,h⟩,rfl⟩

/-- The previously used tree representation is the general construction
up to the canonical reindexing of the coordinates at each source. -/
def generalZeroSumIso : T.ZS.Iso T.bipartition.ZS (Quiver.Iso.refl T.Q.1) where
  vertexIso := fun v => match v with
    | .inl s => (Quiver.Bipartition.reindex (Q:=T.Q.1) (.inl s) (T.outgoingArrows s)).trans
        (T.bipartition.atSource (.inl s) ⟨s,rfl⟩).symm
    | .inr t => (T.bipartition.atSink (.inr t) ⟨t,rfl⟩).symm
  commutes := by
    rintro ⟨⟨s,t⟩,h⟩
    apply LinearMap.ext
    intro x
    let a : T.Q.1.Edge := ⟨(s,t),h⟩
    let L := T.bipartition.atSource (.inl s) ⟨s,rfl⟩
    let K := T.bipartition.atSink (.inr t) ⟨t,rfl⟩
    let z := Quiver.Bipartition.reindex (Q:=T.Q.1) (.inl s) (T.outgoingArrows s) x
    change K.symm (T.ZS.arrow a x) = T.bipartition.ZS.arrow a (L.symm z)
    apply K.injective
    rw [LinearEquiv.apply_symm_apply]
    refine Eq.trans ?_ (T.bipartition.zs_projection a (L.symm z)).symm
    change T.ZS.arrow a x = (L (L.symm z)).val (T.outgoingArrows s ⟨t,h⟩)
    rw [LinearEquiv.apply_symm_apply]
    exact (Quiver.Bipartition.reindex_apply (Q:=T.Q.1) (.inl s) (T.outgoingArrows s) ⟨t,h⟩ x).symm

end KroneckerManuscriptQuiverDefinitions.Graph.ColoredSourceTrivalentTree
