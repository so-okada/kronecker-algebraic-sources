import KingWalterArrows

/-!
Hom bundles over the product. A block from vertex s(k) at x to vertex t(k) at y
transforms by the inverse change of basis at x and the forward one at y.
The choices s = t = id and (s,t) = (source,target) give the two terms of the
complex detecting the diagonal.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace KingWalterExperiment
open KroneckerScopedModuli

variable (D : Datum) {I : Type} [Fintype I] (s t : I → D.V)

abbrev Blocks := ∀ k, Fin (D.dimension (t k)) → Fin (D.dimension (s k)) → ℂ

def blockChange (g h : BasisChanges D) : Blocks D s t →L[ℂ] Blocks D s t :=
  LinearMap.toContinuousLinearMap
    { toFun := fun f k =>
        let F : Matrix (Fin (D.dimension (t k))) (Fin (D.dimension (s k))) ℂ := f k
        (h (t k)).val * F * (g (s k)).val
      map_add' := by
        intro f p
        funext k
        let F : Matrix (Fin (D.dimension (t k))) (Fin (D.dimension (s k))) ℂ := f k
        let A : Matrix (Fin (D.dimension (t k))) (Fin (D.dimension (s k))) ℂ := p k
        let H := (h (t k)).val
        let G := (g (s k)).val
        change H * (F + A) * G = H * F * G + H * A * G
        rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := by
        intro c f
        funext k
        let F : Matrix (Fin (D.dimension (t k))) (Fin (D.dimension (s k))) ℂ := f k
        let H := (h (t k)).val
        let G := (g (s k)).val
        change H * (c • F) * G = c • (H * F * G)
        rw [Matrix.mul_smul, Matrix.smul_mul] }

theorem blockChange_identity (f : Blocks D s t) : blockChange D s t 1 1 f = f := by
  funext k
  let F : Matrix (Fin (D.dimension (t k))) (Fin (D.dimension (s k))) ℂ := f k
  change (1 : Matrix _ _ ℂ) * F * (1 : Matrix _ _ ℂ) = F
  rw [Matrix.one_mul, Matrix.mul_one]

theorem blockChange_comp (g h r w : BasisChanges D) (f : Blocks D s t) :
    blockChange D s t r w (blockChange D s t g h f) =
      blockChange D s t (g * r) (w * h) f := by
  funext k
  let F : Matrix (Fin (D.dimension (t k))) (Fin (D.dimension (s k))) ℂ := f k
  let H := (h (t k)).val
  let G := (g (s k)).val
  let R := (r (s k)).val
  let W := (w (t k)).val
  change W * (H * F * G) * R = W * H * F * (G * R)
  simp only [Matrix.mul_assoc]

theorem blockChange_continuous {X : Type} [TopologicalSpace X] (g h : X → BasisChanges D)
    (hg : ∀ v, Continuous (fun x => (g x v).val))
    (hh : ∀ v, Continuous (fun x => (h x v).val)) :
    Continuous (fun x => blockChange D s t (g x) (h x)) := by
  rw [continuous_clm_apply]
  intro f
  apply continuous_pi
  intro k
  let F : Matrix (Fin (D.dimension (t k))) (Fin (D.dimension (s k))) ℂ := f k
  have hf : Continuous (fun _ : X => F) := continuous_const
  exact ((hh (t k)).matrix_mul hf).matrix_mul (hg (s k))

variable (hz : Nonzero D) {Y : TopCat.{0}} (P : Presentation D Y)
  {α : D.V → ℤ} (hα : degree D α = 1)

def pairDomain (i : Y × Y) : Set (Y × Y) :=
  sectionDomain D hz P i.1 ×ˢ sectionDomain D hz P i.2

def homBundle : VectorBundleCore ℂ (Y × Y) (Blocks D s t) (Y × Y) where
  baseSet := pairDomain D hz P
  isOpen_baseSet i := (sectionDomain_spec D hz P i.1).1.prod (sectionDomain_spec D hz P i.2).1
  indexAt := id
  mem_baseSet_at x := ⟨(sectionDomain_spec D hz P x.1).2.1, (sectionDomain_spec D hz P x.2).2.1⟩
  coordChange i j x := blockChange D s t
    (transition D hz P hα j.1 i.1 x.1) (transition D hz P hα i.2 j.2 x.2)
  coordChange_self := by
    intro i x hx f
    rw [transition_identity D hz P hα i.1 x.1 hx.1, transition_identity D hz P hα i.2 x.2 hx.2]
    exact blockChange_identity D s t f
  continuousOn_coordChange := by
    intro i j
    rw [continuousOn_iff_continuous_domRestrict]
    let U := pairDomain D hz P i ∩ pairDomain D hz P j
    refine blockChange_continuous D s t
      (fun x : U => transition D hz P hα j.1 i.1 x.val.1)
      (fun x : U => transition D hz P hα i.2 j.2 x.val.2) ?_ ?_
    · intro v
      let p : U → overlap D hz P j.1 i.1 :=
        fun x => ⟨x.val.1, x.property.2.1, x.property.1.1⟩
      have hp : Continuous p := continuous_subtypeVal.fst.subtype_mk _
      exact (continuousOn_iff_continuous_domRestrict.mp
        (transition_continuous D hz P hα j.1 i.1 v)).comp hp
    · intro v
      let p : U → overlap D hz P i.2 j.2 :=
        fun x => ⟨x.val.2, x.property.1.2, x.property.2.2⟩
      have hp : Continuous p := continuous_subtypeVal.snd.subtype_mk _
      exact (continuousOn_iff_continuous_domRestrict.mp
        (transition_continuous D hz P hα i.2 j.2 v)).comp hp
  coordChange_comp := by
    intro i j k x hx f
    rw [blockChange_comp, transition_comp D hz P hα k.1 j.1 i.1 x.1 hx.2.1 hx.1.2.1 hx.1.1.1,
      transition_comp D hz P hα i.2 j.2 k.2 x.2 hx.1.1.2 hx.1.2.2 hx.2.2]

end KingWalterExperiment
