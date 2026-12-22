import KingWalterPoleNormalize
import KingWalterMVNatural

/-! The two complements of the polar rays are contractible.
Their intersection retracts onto the punctured vector space. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace KingWalterExperiment
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Module
open DifferentialGeometry.Homology KingDimcaExperiment KroneckerOrdinarySingularEuler
open scoped unitInterval Topology

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]

def polarSide (E : Type) [NormedAddCommGroup E] (a : ℝ) :
    Set (TopCat.of (suspendedFiber E)) := {p | p.val.1 ≠ 0 ∨ 0 < a * p.val.2}

theorem polarSide_open (E : Type) [NormedAddCommGroup E] (a : ℝ) :
    IsOpen (polarSide E a) := by
  have h : IsOpen {p : suspendedFiber E | p.val.1 ≠ 0} :=
    isOpen_ne_fun continuous_subtypeVal.fst continuous_const
  have k : IsOpen {p : suspendedFiber E | 0 < a * p.val.2} :=
    isOpen_lt continuous_const (continuous_const.mul continuous_subtypeVal.snd)
  exact h.union k

theorem polarSide_cover (E : Type) [NormedAddCommGroup E] (p : suspendedFiber E) :
    p ∈ polarSide E 1 ∨ p ∈ polarSide E (-1) := by
  rcases p.property with hv | hr
  · exact Or.inl (Or.inl hv)
  rcases lt_or_gt_of_ne hr with h | h
  · exact Or.inr (Or.inr (by simpa using h))
  · exact Or.inl (Or.inr (by simpa using h))

theorem polarSide_contractible (a : ℝ) (ha : a ≠ 0) : ContractibleSpace (polarSide E a) := by
  let U := polarSide E a
  let p : U := ⟨⟨(0,a),Or.inr ha⟩,Or.inr (mul_self_pos.mpr ha)⟩
  let f := fun q : I × U =>
    ((1 - q.1.val) • q.2.val.val.1,(1 - q.1.val) * q.2.val.val.2 + q.1.val * a)
  have ht : Continuous (fun q : I × U => q.1.val) := continuous_subtypeVal.comp continuous_fst
  have hx : Continuous (fun q : I × U => q.2.val.val) :=
    continuous_subtypeVal.comp (continuous_subtypeVal.comp continuous_snd)
  have hf : Continuous f := ((continuous_const.sub ht).smul hx.fst).prodMk
    (((continuous_const.sub ht).mul hx.snd).add (ht.mul continuous_const))
  have h (q : I × U) : (f q).1 ≠ 0 ∨ 0 < a * (f q).2 := by
    by_cases he : q.1.val = 1
    · right
      simpa [f,he] using mul_self_pos.mpr ha
    have hpos : 0 < 1 - q.1.val := sub_pos.mpr (lt_of_le_of_ne q.1.property.2 he)
    rcases q.2.property with hv | hr
    · exact Or.inl (smul_ne_zero hpos.ne' hv)
    · right
      have hp := add_pos_of_pos_of_nonneg (mul_pos hpos hr)
        (mul_nonneg q.1.property.1 (mul_self_nonneg a))
      change 0 < a * ((1 - q.1.val) * q.2.val.val.2 + q.1.val * a)
      rw [show a * ((1 - q.1.val) * q.2.val.val.2 + q.1.val * a) =
        (1 - q.1.val) * (a * q.2.val.val.2) + q.1.val * (a * a) by ring]
      exact hp
  let g := fun q : I × U => (⟨f q,(h q).imp_right
    (fun hp he => (show 0 < a * (f q).2 from hp).ne' (by rw [he,mul_zero]))⟩ : suspendedFiber E)
  have hg : Continuous g := hf.subtype_mk _
  apply (contractible_iff_id_nullhomotopic _).mpr
  refine ⟨p,⟨{ toFun := fun q => ⟨g q,h q⟩
               continuous_toFun := hg.subtype_mk _
               map_zero_left := ?_
               map_one_left := ?_ }⟩⟩
  · intro x
    apply Subtype.ext
    apply Subtype.ext
    change f (0,x) = x.val.val
    simp [f]
  · intro x
    apply Subtype.ext
    apply Subtype.ext
    change f (1,x) = (0,a)
    simp [f]

abbrev middleBand (E : Type) [NormedAddCommGroup E] :=
  (polarSide E 1 ∩ polarSide E (-1) : Set (TopCat.of (suspendedFiber E)))

def dropHeight : TopCat.of (middleBand E) ⟶ TopCat.of (nonzeroVectors E) := by
  have hn (x : middleBand E) : x.val.val.1 ≠ 0 := by
    intro h
    have hl : 0 < 1 * x.val.val.2 := Or.resolve_left x.property.1 (not_not.mpr h)
    have hr : 0 < -1 * x.val.val.2 := Or.resolve_left x.property.2 (not_not.mpr h)
    linarith
  exact TopCat.ofHom ⟨fun x => ⟨x.val.val.1,Set.mem_univ _,hn x⟩,
    (continuous_subtypeVal.comp continuous_subtypeVal).fst.subtype_mk _⟩

def equatorMap : TopCat.of (nonzeroVectors E) ⟶ TopCat.of (middleBand E) := by
  let f := fun x : nonzeroVectors E =>
    (⟨(x.val,0),Or.inl x.property.2⟩ : suspendedFiber E)
  have hf : Continuous f := (continuous_subtypeVal.prodMk continuous_const).subtype_mk _
  exact TopCat.ofHom ⟨fun x => ⟨f x,Or.inl x.property.2,Or.inl x.property.2⟩,hf.subtype_mk _⟩

theorem equator_retract (n : ℕ) (z : Homology (TopCat.of (middleBand E)) n) :
    inducedQ (equatorMap E) n (inducedQ (dropHeight E) n z) = z := by
  let B := middleBand E
  let f := fun p : I × B => (p.2.val.val.1,p.1.val * p.2.val.val.2)
  have hx : Continuous (fun p : I × B => p.2.val.val) :=
    continuous_subtypeVal.comp (continuous_subtypeVal.comp continuous_snd)
  have hf : Continuous f :=
    hx.fst.prodMk ((continuous_subtypeVal.comp continuous_fst).mul hx.snd)
  have hn (p : I × B) : (f p).1 ≠ 0 := (dropHeight E p.2).property.2
  let g := fun p : I × B => (⟨f p,Or.inl (hn p)⟩ : suspendedFiber E)
  have hg : Continuous g := hf.subtype_mk _
  let j : TopCat.of B ⟶ TopCat.of B := dropHeight E ≫ equatorMap E
  have h : j.hom.Homotopic (ContinuousMap.id B) := by
    refine ⟨{ toFun := fun p => ⟨g p,Or.inl (hn p),Or.inl (hn p)⟩
              continuous_toFun := hg.subtype_mk _
              map_zero_left := ?_
              map_one_left := ?_ }⟩
    · intro x
      apply Subtype.ext
      apply Subtype.ext
      change f (0,x) = (x.val.val.1,0)
      simp [f]
    · intro x
      apply Subtype.ext
      apply Subtype.ext
      change f (1,x) = x.val.val
      simp [f]
  rw [inducedQ_comp,inducedQ_homotopic j (𝟙 (TopCat.of B)) h,inducedQ_id]

end KingWalterExperiment
