import KroneckerFrameIdentity
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! The fixed-total color count used in Corollary 10.12 (`cor:upper-bound`, p. 211), equation (10.11).
The grade totals follow directly from the connected execution and its surplus.
Colors of grade k are encoded by k-element subsets of an m-element palette. -/
noncomputable section
set_option autoImplicit false
open scoped BigOperators

namespace KroneckerEntropyFiniteCount
open KroneckerColoring KroneckerStack KroneckerFrameIdentity
attribute [local instance] Classical.decEq Classical.propDecidable

def subsetEquiv (m k : ℕ) :
    Fin (m.choose k) ≃ {s : Finset (Fin m) // s.card = k} :=
  (Fintype.equivFinOfCardEq (by simp [Fintype.card_finset_len])).symm

def paletteSubset {m : ℕ} (c : Palette m) : Finset (Fin m) :=
  (subsetEquiv m c.1.val c.2).val

@[simp] theorem paletteSubset_card {m : ℕ} (c : Palette m) :
    (paletteSubset c).card = grade c :=
  (subsetEquiv m c.1.val c.2).property

theorem paletteSubset_injective (m : ℕ) :
    Function.Injective (@paletteSubset m) := by
  rintro ⟨k, c⟩ ⟨l, d⟩ h
  have hk : k = l := Fin.ext (by
    have hh := congrArg Finset.card h
    simpa only [paletteSubset_card, grade] using hh)
  subst l
  have hc : c = d := (subsetEquiv m k.val).injective (Subtype.ext h)
  subst d
  rfl

def selected {α : Type*} [Fintype α] {m : ℕ} (g : α → Palette m) :
    Finset (Σ _ : α, Fin m) :=
  Finset.univ.sigma (fun i => paletteSubset (g i))

@[simp] theorem selected_card {α : Type*} [Fintype α] {m : ℕ}
    (g : α → Palette m) : (selected g).card = ∑ i, grade (g i) := by
  simp [selected]

theorem selected_injective {α : Type*} [Fintype α] (m : ℕ) :
    Function.Injective (@selected α _ m) := by
  intro g h he
  funext i
  apply paletteSubset_injective m
  ext j
  have hh := Finset.ext_iff.mp he (⟨i, j⟩ : Σ _ : α, Fin m)
  simpa [selected] using hh

/-- Forgetting connectedness while retaining a prescribed total grade. -/
theorem fixed_total_card_le {α : Type*} [Fintype α] (m k : ℕ) :
    Nat.card {g : α → Palette m // ∑ i, grade (g i) = k} ≤
      (m * Fintype.card α).choose k := by
  classical
  rw [Nat.card_eq_fintype_card]
  let f : {g : α → Palette m // ∑ i, grade (g i) = k} →
      {s : Finset (Σ _ : α, Fin m) // s.card = k} :=
    fun g => ⟨selected g.val, (selected_card g.val).trans g.property⟩
  have hf : Function.Injective f := by
    intro g h he
    apply Subtype.ext
    exact selected_injective m (congrArg Subtype.val he)
  have hc := Fintype.card_le_of_injective f hf
  simpa [Fintype.card_finset_len, Fintype.card_sigma, Nat.mul_comm] using hc

abbrev Direction (shape : ℕ → Bool) (n : ℕ) (b : Bool) :=
  {i : Fin n // shape i.val = b}

theorem sum_direction {n : ℕ} (shape : ℕ → Bool) (b : Bool) (f : Fin n → ℤ) :
    (∑ i : Direction shape n b, f i.val) =
      ∑ i : Fin n, if shape i.val = b then f i else 0 := by
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype _ (by simp) f).symm

theorem horizontal_total {m n : ℕ} (shape : ℕ → Bool) (g : Coloring m n) :
    ((∑ i : Direction shape n true, grade (g i.val) : ℕ) : ℤ) = HTotal shape g := by
  rw [Nat.cast_sum, sum_direction shape true (fun i => (grade (g i) : ℤ))]
  unfold HTotal
  apply Finset.sum_congr rfl
  intro i _
  cases shape i.val <;> simp [paint, KroneckerCompatibility.hGrade]

theorem vertical_total {m n : ℕ} (shape : ℕ → Bool) (g : Coloring m n) :
    ((∑ i : Direction shape n false, grade (g i.val) : ℕ) : ℤ) = VTotal shape g := by
  rw [Nat.cast_sum, sum_direction shape false (fun i => (grade (g i) : ℤ))]
  unfold VTotal
  apply Finset.sum_congr rfl
  intro i _
  cases shape i.val <;> simp [paint, KroneckerCompatibility.vGrade]

theorem horizontal_count (shape : ℕ → Bool) (n : ℕ) :
    (Fintype.card (Direction shape n true) : ℤ) = HEdges shape n := by
  calc
    _ = ∑ _i : Direction shape n true, (1 : ℤ) := by simp
    _ = _ := sum_direction shape true (fun _ => 1)

theorem vertical_count (shape : ℕ → Bool) (n : ℕ) :
    (Fintype.card (Direction shape n false) : ℤ) = VEdges shape n := by
  calc
    _ = ∑ _i : Direction shape n false, (1 : ℤ) := by simp
    _ = ∑ i : Fin n, if shape i.val = false then (1 : ℤ) else 0 :=
      sum_direction shape false (fun _ => 1)
    _ = VEdges shape n := by
      unfold VEdges
      apply Finset.sum_congr rfl
      intro i _
      cases shape i.val <;> simp

/-- The two total-grade identities in the proof of Corollary 10.12 (`cor:upper-bound`, p. 211).
This is a direct use of the node debt and surplus identities. -/
theorem connected_frame_totals (p : Parameters)
    (g : Coloring p.m (frameLength p))
    (hc : Connected p.m (word (frameShape p) g) 0) :
    HTotal (frameShape p) g = p.b ∧ VTotal (frameShape p) g = p.a := by
  have ht := node_totals (frameShape p) g (connected_iff.mp hc).1
  have hh := KroneckerDyck.frame_edge_counts
    (show 0 < p.d₁ by have := p.ha; have := p.hd₁; omega)
    (show 0 < p.d₂ by have := p.ha; have := p.hab; have := p.hd₂; omega)
    p.determinant
  change HEdges (frameShape p) (frameLength p) = (p.a : ℤ) + 1 ∧
    VEdges (frameShape p) (frameLength p) = p.b at hh
  exact ⟨ht.1.trans hh.2, by omega⟩

/-- Independent horizontal and vertical color choices with fixed totals. -/
theorem fixed_direction_card_le (m n a b : ℕ) (shape : ℕ → Bool)
    (P : Coloring m n → Prop)
    (htot : ∀ g, P g → HTotal shape g = b ∧ VTotal shape g = a)
    (hh : HEdges shape n = (a : ℤ) + 1) (hv : VEdges shape n = b) :
    Nat.card {g : Coloring m n // P g} ≤
      (m * (a + 1)).choose b * (m * b).choose a := by
  classical
  let H := Direction shape n true
  let V := Direction shape n false
  let CH := {g : H → Palette m // ∑ i, grade (g i) = b}
  let CV := {g : V → Palette m // ∑ i, grade (g i) = a}
  let f : {g : Coloring m n // P g} → CH × CV := fun g =>
    ⟨⟨fun i => g.val i.val, by
      have ht := (htot g.val g.property).1
      rw [← horizontal_total] at ht
      exact_mod_cast ht⟩,
     ⟨fun i => g.val i.val, by
      have ht := (htot g.val g.property).2
      rw [← vertical_total] at ht
      exact_mod_cast ht⟩⟩
  have hf : Function.Injective f := by
    intro g h he
    apply Subtype.ext
    funext i
    cases hi : shape i.val with
    | false => exact congrFun (congrArg (fun x : CH × CV => x.2.val) he) ⟨i, hi⟩
    | true => exact congrFun (congrArg (fun x : CH × CV => x.1.val) he) ⟨i, hi⟩
  have hH : Fintype.card H = a + 1 := by
    have h := (horizontal_count shape n).trans hh
    exact_mod_cast h
  have hV : Fintype.card V = b := by
    have h := (vertical_count shape n).trans hv
    exact_mod_cast h
  calc
    _ ≤ Nat.card (CH × CV) := Nat.card_le_card_of_injective f hf
    _ = Nat.card CH * Nat.card CV := Nat.card_prod _ _
    _ ≤ (m * Fintype.card H).choose b * (m * Fintype.card V).choose a :=
      Nat.mul_le_mul (fixed_total_card_le (α := H) m b)
        (fixed_total_card_le (α := V) m a)
    _ = _ := by rw [hH, hV]

/-- The product of binomial coefficients in equation (10.11). -/
theorem connected_frame_card_le (p : Parameters) :
    Nat.card {g : Coloring p.m (frameLength p) //
      Connected p.m (word (frameShape p) g) 0} ≤
        (p.m * (p.a + 1)).choose p.b * (p.m * p.b).choose p.a := by
  have hh := KroneckerDyck.frame_edge_counts
    (show 0 < p.d₁ by have := p.ha; have := p.hd₁; omega)
    (show 0 < p.d₂ by have := p.ha; have := p.hab; have := p.hd₂; omega)
    p.determinant
  exact fixed_direction_card_le p.m (frameLength p) p.a p.b (frameShape p)
    (fun g => Connected p.m (word (frameShape p) g) 0)
    (connected_frame_totals p) hh.1 hh.2

end KroneckerEntropyFiniteCount
