import StackGluing

/-!
# Products of glued stacks

This module supports the finite homology argument for the orbit spaces in §2.1.
-/

noncomputable section
set_option autoImplicit false
namespace KingDimcaExperiment
open Set TauCeti

/-- A selection of stack cells with separate sets of section and sector indices. -/
def selectedStack {X : Type} {k : ℕ} (θ : Fin k → X → ℝ)
    (I : Set (Fin k)) (J : Set (Fin (k + 1))) : Set (X × ℝ) :=
  {z | (∃ i ∈ I, z ∈ sectionSet θ i) ∨ ∃ j ∈ J, z ∈ sectorSet θ j}

theorem selectedStack_transport {X : Type} {k : ℕ} {θ : Fin k → X → ℝ}
    (I : Set (Fin k)) (J : Set (Fin (k + 1))) {x y : X}
    (f : ℝ ≃o ℝ) (hf : ∀ i, f (θ i x) = θ i y) (t : ℝ) :
    (x, t) ∈ selectedStack θ I J ↔ (y, f t) ∈ selectedStack θ I J := by
  simp only [selectedStack, mem_ofPred_eq, mem_sectionSet, mem_sectorSet, ← hf,
    f.injective.eq_iff, f.lt_iff_lt]

variable {X F T ι : Type} [TopologicalSpace X] [TopologicalSpace F]
    [TopologicalSpace T] [Finite ι]

/-- A product for a union of stacks over a finite closed cover. Charts
can use different lists. Only the distinct heights on overlaps must agree.
The selection rule need only hold on the stratum inside each closed chart. -/
theorem glued_stack_product (e : X ≃ₜ F × T) (t₀ : T)
    (D : ι → Set X) (hd : ∀ i, IsClosed (D i)) (cover : ∀ x, ∃ i, x ∈ D i)
    (stable : ∀ i (x : D i), e.symm ((e x.val).1, t₀) ∈ D i)
    (k : ι → ℕ) (θ : ∀ i, Fin (k i) → D i → ℝ)
    (ct : ∀ i l, Continuous (θ i l)) (mt : ∀ i x, Monotone fun l => θ i l x)
    (same : ∀ i (x y : D i), (e x.val).1 = (e y.val).1 → ∀ l m,
      θ i l x = θ i m x ↔ θ i l y = θ i m y)
    (match_on : ∀ i j x (hi : x ∈ D i) (hj : x ∈ D j),
      (range fun l => θ i l ⟨x, hi⟩) = range fun m => θ j m ⟨x, hj⟩)
    (U : ∀ i, Set (D i)) (active : ∀ x, ∃ i, ∃ h : x ∈ D i, (⟨x, h⟩ : D i) ∈ U i)
    (reset : ∀ i (x : D i), x ∈ U i → (⟨e.symm ((e x.val).1, t₀), stable i x⟩ : D i) ∈ U i)
    (S : Set (X × ℝ))
    (cells : ∀ i, ∃ I J, ∀ x ∈ U i, ∀ t, (x.val, t) ∈ S ↔ (x, t) ∈ selectedStack (θ i) I J) :
    ∃ u : S ≃ₜ {z : F × ℝ // (e.symm (z.1, t₀), z.2) ∈ S} × T,
      ∀ z, (u z).2 = (e z.val.1).2 ∧ (u z).1.val.1 = (e z.val.1).1 := by
  let r := fun x => e.symm ((e x).1, t₀)
  have cr : Continuous r := by unfold r; fun_prop
  let q := fun i (x : D i) => (⟨r x.val, stable i x⟩ : D i)
  have cq (i) : Continuous (q i) := (cr.comp continuous_subtypeVal).subtype_mk _
  let v := fun i l (x : D i) => θ i l (q i x)
  have hv (i) (x : D i) : (e x.val).1 = (e (q i x).val).1 := by
    change (e x.val).1 = (e (e.symm ((e x.val).1, t₀))).1
    rw [e.apply_symm_apply]
  obtain ⟨f, cf, cg, hf, _⟩ := closed_stack_transport D hd cover k θ v ct
    (fun i l => (ct i l).comp (cq i)) mt (fun i x => mt i (q i x))
    (fun i x => same i x (q i x) (hv i x)) match_on
    (fun i j x hi hj => match_on i j (r x) (stable i ⟨x, hi⟩) (stable j ⟨x, hj⟩))
  let A := {z : F × ℝ | (e.symm (z.1, t₀), z.2) ∈ S}
  let w := lift_stack_coordinates e f cf cg
  have mem (z : X × ℝ) : z ∈ S ↔ (w z).1 ∈ A := by
    obtain ⟨i, hi, hx⟩ := active z.1
    obtain ⟨I, J, sel⟩ := cells i
    let x : D i := ⟨z.1, hi⟩
    exact (sel x hx z.2).trans ((selectedStack_transport I J (x := x) (y := q i x)
      (f z.1) (hf i x) z.2).trans (sel (q i x) (reset i x hx) (f z.1 z.2)).symm)
  obtain ⟨u, hu⟩ := restrict_product_coordinates_full w S A mem
  exact ⟨u, fun z => ⟨congrArg (Prod.snd : (F × ℝ) × T → T) (hu z),
    congrArg (fun p : (F × ℝ) × T => p.1.1) (hu z)⟩⟩

end KingDimcaExperiment

#print axioms KingDimcaExperiment.selectedStack_transport
#print axioms KingDimcaExperiment.glued_stack_product
