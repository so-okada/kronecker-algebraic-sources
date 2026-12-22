import KroneckerReinekeCompactComparison

/-! Passage from homogeneous vanishing tests to a common affine chart.
Taking powers gives the same character on both sides.

This step enters the separation of stable Kronecker orbits in §2.1.
The Lean source is the Reineke experiment documented in ../REINEKE.md. -/

noncomputable section
set_option autoImplicit false

namespace Reineke.Coordinates
open KroneckerPublishedModuli KroneckerStableOrbitEuler

variable {D : Datum}

def HomogeneousSeparation (D : Datum) : Prop :=
  ∀ M N : Matrices D, ¬ orbitRel D.source D.target D.dimension D.weight M N →
    ∃ n : ℕ, 0 < n ∧ ∃ f : Form D n, readForm f M ≠ 0 ∧ readForm f N = 0

def powerForm {n : ℕ} (f : Form D n) (k : ℕ) : Form D (n*k) where
  poly := f.poly ^ k
  law g M := by
    unfold value
    rw [map_pow, map_pow]
    have he := f.law g M
    unfold value at he
    rw [he, mul_pow]
    simp only [factor, pow_mul, Units.val_pow_eq_pow_val]

def addForm {n : ℕ} (f g : Form D n) : Form D n where
  poly := f.poly + g.poly
  law u M := by
    have hf := f.law u M
    have hg := g.law u M
    unfold value at hf hg ⊢
    rw [map_add, map_add, hf, hg, mul_add]

theorem power_read {n : ℕ} (f : Form D n) (k : ℕ) (M : Matrices D) :
    readForm (powerForm f k) M = readForm f M ^ k := by
  unfold readForm value powerForm
  exact map_pow _ _ _

theorem add_read {n : ℕ} (f g : Form D n) (M : Matrices D) :
    readForm (addForm f g) M = readForm f M + readForm g M := by
  unfold readForm value addForm
  exact map_add _ _ _

theorem separates_of_homogeneous (H : HomogeneousSeparation D) : Separates D := by
  intro M N h
  obtain ⟨n,hn,f,hf,hf'⟩ := H M N h
  obtain ⟨k,hk,g,hg,hg'⟩ := H N M (fun e => h (orbitRel_symm _ _ _ _ e))
  have hG : ∃ G : Form D (n*k), readForm G N ≠ 0 ∧ readForm G M = 0 := by
    rw [Nat.mul_comm]
    exact ⟨powerForm g n, by rw [power_read]; exact pow_ne_zero _ hg,
      by rw [power_read,hg',zero_pow hn.ne']⟩
  obtain ⟨G,hGN,hGM⟩ := hG
  let F := powerForm f k
  have hFM : readForm F M ≠ 0 := by rw [show F = powerForm f k from rfl,power_read]; exact pow_ne_zero _ hf
  have hFN : readForm F N = 0 := by rw [show F = powerForm f k from rfl,power_read,hf',zero_pow hk.ne']
  refine ⟨⟨n*k, Nat.mul_pos hn hk, F, addForm F G⟩, ?_, ?_, ?_⟩
  · change readForm (addForm F G) M ≠ 0
    rwa [add_read,hGM,add_zero]
  · change readForm (addForm F G) N ≠ 0
    rwa [add_read,hFN,zero_add]
  · change readForm F M / readForm (addForm F G) M ≠ readForm F N / readForm (addForm F G) N
    rw [add_read, hGM, add_zero, div_self hFM, hFN, zero_div]
    exact one_ne_zero

end Reineke.Coordinates
