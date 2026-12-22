import WeightedExtension

/-!
# Semialgebraic extensions

This module supports the finite homology argument for the orbit spaces in §2.1.
-/

noncomputable section
set_option autoImplicit false
namespace KingDimcaExperiment
open Set Metric MvPolynomial

variable {σ τ : Type} [Fintype σ] {A : Set (σ → ℝ)} {f : (σ → ℝ) → ℝ}

def scalarGraph (A : Set (σ → ℝ)) (f : (σ → ℝ) → ℝ) : Set (σ ⊕ Unit → ℝ) :=
  {z | z ∘ Sum.inl ∈ A ∧ z (.inr ()) = f (z ∘ Sum.inl)}

theorem semi_weighted_lower (hg : TauCeti.IsSemialgebraic (scalarGraph A f))
    (hb : UnitBounds A f) (hn : A.Nonempty) (u : σ → τ) (q : MvPolynomial τ ℝ) :
    TauCeti.IsSemialgebraic {x : τ → ℝ | eval x q ≤ weightedDistance A f (x ∘ u)} := by
  let J := τ ⊕ ((σ ⊕ Unit) ⊕ Unit)
  let v : σ ⊕ Unit → J := fun i => .inr (.inl i)
  let r : J := .inr (.inr ())
  let a : σ → MvPolynomial J ℝ := fun i => X (.inl (u i))
  let b : σ → MvPolynomial J ℝ := fun i => X (v (.inl i))
  have h₁ := TauCeti.isSemialgebraic_setOf_dist_eval_le a b (X r)
  have h₂ := TauCeti.isSemialgebraic_setOf_dist_eval_lt a b (X r)
  have h₃ := TauCeti.isSemialgebraic_eval_nonneg
    (X (v (.inr ())) * X r - rename Sum.inl q)
  convert (((hg.preimage_comp v).inter (h₁.inter h₂.compl)).compl.union h₃).setOf_forall_sumElim
    using 1
  ext x
  simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_compl_iff, mem_preimage,
    scalarGraph, a, b, v, r, Function.comp_def, Sum.elim_inr, eval_X,
    map_sub, map_mul, eval_rename, sub_nonneg, or_iff_not_imp_left, not_not]
  constructor
  · intro h w hw
    obtain ⟨⟨ha, he⟩, hle, hge⟩ := hw
    change dist (x ∘ u) (fun i => w (.inl (.inl i))) ≤ w (.inr ()) at hle
    change ¬ dist (x ∘ u) (fun i => w (.inl (.inl i))) < w (.inr ()) at hge
    change eval x q ≤ w (.inl (.inr ())) * w (.inr ())
    rw [he, ← le_antisymm hle (le_of_not_gt hge)]
    exact h.trans (weighted_le hb _ ha)
  · intro h
    apply le_weighted hn
    intro y hy
    exact h (Sum.elim (Sum.elim y (fun _ => f y)) (fun _ => dist (x ∘ u) y))
      ⟨⟨hy, rfl⟩, le_refl (dist (x ∘ u) y), lt_irrefl (dist (x ∘ u) y)⟩

theorem semi_weighted_eq (hg : TauCeti.IsSemialgebraic (scalarGraph A f))
    (hb : UnitBounds A f) (hn : A.Nonempty) (u : σ → τ) (q : MvPolynomial τ ℝ) :
    TauCeti.IsSemialgebraic {x : τ → ℝ | eval x q = weightedDistance A f (x ∘ u)} := by
  have hl := semi_weighted_lower hg hb hn (Sum.inl ∘ u : σ → τ ⊕ Unit) (X (.inr ()))
  have hr := TauCeti.isSemialgebraic_eval_nonneg (R := ℝ)
    (rename (Sum.inl : τ → τ ⊕ Unit) q - X (.inr ()))
  convert (semi_weighted_lower hg hb hn u q).inter
    (hl.compl.union hr).setOf_forall_sumElim using 1
  ext x
  simp only [mem_ofPred_eq, mem_inter_iff, mem_union, mem_compl_iff, eval_X, eval_rename,
    map_sub, sub_nonneg, Function.comp_def, or_iff_not_imp_left, not_not]
  constructor
  · intro h
    exact ⟨h.le, fun _ hh => hh.trans h.ge⟩
  · rintro ⟨h, hu⟩
    exact le_antisymm h (hu (fun _ => weightedDistance A f (x ∘ u)) le_rfl)

#print axioms KingDimcaExperiment.semi_weighted_lower
#print axioms KingDimcaExperiment.semi_weighted_eq

theorem extendBounded_graph {S : Set (σ → ℝ)} (hs : TauCeti.IsSemialgebraic S)
    (ha : TauCeti.IsSemialgebraic A) (hg : TauCeti.IsSemialgebraic (scalarGraph A f))
    (hb : UnitBounds A f) (hc : S ∩ closure A ⊆ A) :
    TauCeti.IsSemialgebraic (scalarGraph S (extendBounded A f)) := by
  rcases A.eq_empty_or_nonempty with rfl | hn
  · convert (hs.preimage_comp Sum.inl).inter
      (TauCeti.isSemialgebraic_eval_eq_zero (R := ℝ)
        (X (Sum.inr () : σ ⊕ Unit) - 1)) using 1
    ext x
    simp [scalarGraph, extendBounded, sub_eq_zero]
  let u : σ → (σ ⊕ Unit) ⊕ Unit := fun i => .inl (.inl i)
  let r : (σ ⊕ Unit) ⊕ Unit := .inr ()
  let v : (σ ⊕ Unit) ⊕ Unit := .inl (.inr ())
  have hdist := semi_distance_eq ha u (X r)
  have hweight := semi_weighted_eq hg hb hn u (X v * X r)
  have he := (hdist.inter hweight).compl.setOf_forall_sumElim.compl
  convert (hs.preimage_comp Sum.inl).inter
    (hg.union ((ha.compl.preimage_comp Sum.inl).inter he)) using 1
  ext x
  simp only [scalarGraph, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_union,
    mem_compl_iff, not_forall, not_not, u, r, v, Function.comp_def, eval_X, map_mul,
    Sum.elim_inl, Sum.elim_inr]
  apply and_congr_right
  intro hx
  by_cases h : x ∘ Sum.inl ∈ A
  · change x (.inr ()) = extendBounded A f (x ∘ Sum.inl) ↔ _
    rw [extendBounded_eq h]
    exact ⟨fun e => Or.inl ⟨h, e⟩, fun e => (e.resolve_right (fun k => k.1 h)).2⟩
  · have hp := (infDist_pos_iff_notMem_closure hn).mp
      (show x ∘ Sum.inl ∉ closure A from fun k => h (hc ⟨hx, k⟩))
    change x (.inr ()) = extendBounded A f (x ∘ Sum.inl) ↔ _
    rw [show extendBounded A f (x ∘ Sum.inl) =
      weightedDistance A f (x ∘ Sum.inl) / infDist (x ∘ Sum.inl) A by
        simp [extendBounded, h, hn], eq_div_iff hp.ne']
    constructor
    · intro e
      exact Or.inr ⟨h, fun _ => infDist (x ∘ Sum.inl) A, rfl, e⟩
    · rintro (⟨ha', _⟩ | ⟨_, w, hw, he'⟩)
      · exact (h ha').elim
      · rw [← show w () = infDist (x ∘ Sum.inl) A from hw]
        exact he'

theorem bounded_semialgebraic_extension {S : Set (σ → ℝ)}
    (hs : TauCeti.IsSemialgebraic S) (ha : TauCeti.IsSemialgebraic A)
    (hg : TauCeti.IsSemialgebraic (scalarGraph A f)) (hb : UnitBounds A f)
    (hc : S ∩ closure A ⊆ A) (hf : ContinuousOn f A) :
    ∃ g : (σ → ℝ) → ℝ, EqOn g f A ∧ ContinuousOn g S ∧ UnitBounds S g ∧
      TauCeti.IsSemialgebraic (scalarGraph S g) :=
  ⟨extendBounded A f, extendBounded_eq, continuousOn_extendBounded hb hc hf,
    extendBounded_bounds hb hc, extendBounded_graph hs ha hg hb hc⟩

end KingDimcaExperiment
#print axioms KingDimcaExperiment.extendBounded_graph
#print axioms KingDimcaExperiment.bounded_semialgebraic_extension
