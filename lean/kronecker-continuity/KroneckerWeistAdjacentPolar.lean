import KroneckerWeistAdjacentBalanceOperator
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-! Clearing denominators in the balance variable. With b = X^d, a polar
part at level n is a sum of qⱼ p^j b^(n-1-j), where deg qⱼ < d.
No nonzero such sum is divisible by b^n if p has nonzero constant term. -/
set_option autoImplicit false
noncomputable section
namespace WeistAdjacent
open PowerSeries

variable {d n : ℕ} {p f g : Bal}

def Polar (d : ℕ) (p : Bal) : ℕ → Bal → Prop
  | 0, z => z = 0
  | n+1, z => ∃ a r : Bal, dropLow d a = 0 ∧ Polar d p n r ∧
      z = (X^d)^n*a + p*r

theorem polar_zero (d : ℕ) (p : Bal) (n : ℕ) : Polar d p n 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact ⟨0,0,map_zero _,ih,by ring⟩

theorem Polar.add (hf : Polar d p n f) (hg : Polar d p n g) :
    Polar d p n (f+g) := by
  induction n generalizing f g with
  | zero => simp_all [Polar]
  | succ n ih =>
    obtain ⟨a,r,ha,hr,rfl⟩ := hf
    obtain ⟨b,s,hb,hs,rfl⟩ := hg
    exact ⟨a+b,r+s,by rw [map_add,ha,hb,add_zero],ih hr hs,by ring⟩

theorem Polar.scale (hf : Polar d p n f) (c : Time) : Polar d p n (C c*f) := by
  induction n generalizing f with
  | zero => change f=0 at hf; rw [hf,mul_zero]; rfl
  | succ n ih =>
    obtain ⟨a,r,ha,hr,rfl⟩ := hf
    refine ⟨C c*a,C c*r,?_,ih hr,by ring⟩
    apply PowerSeries.ext
    intro i
    rw [coeff_drop,coeff_C_mul,← coeff_drop,ha,map_zero,mul_zero]

theorem Polar.sub (hf : Polar d p n f) (hg : Polar d p n g) :
    Polar d p n (f-g) := by
  simpa [sub_eq_add_neg] using hf.add (hg.scale (-1))

theorem Polar.sum {I : Type} (s : Finset I) (u : I → Bal)
    (h : ∀ i ∈ s, Polar d p n (u i)) : Polar d p n (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using polar_zero d p n
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))

theorem Polar.raise (hf : Polar d p n f) : Polar d p (n+1) (p*f) :=
  ⟨0,f,map_zero _,hf,by ring⟩

theorem Polar.pad (hf : Polar d p n f) : Polar d p (n+1) (X^d*f) := by
  induction n generalizing f with
  | zero => change f = 0 at hf; rw [hf,mul_zero]; exact polar_zero _ _ _
  | succ n ih =>
    obtain ⟨a,r,ha,hr,rfl⟩ := hf
    exact ⟨a,X^d*r,ha,ih hr,by ring⟩

theorem polar_low (n : ℕ) (hf : dropLow d f = 0) :
    Polar d p (n+1) ((X^d)^n*f) :=
  ⟨f,0,hf,polar_zero _ _ _,by ring⟩

theorem drop_shift (d : ℕ) (f : Bal) : dropLow d (X^d*f) = f := by
  apply PowerSeries.ext
  intro i
  rw [coeff_drop, coeff_X_pow_mul]

theorem cancel_power {p f : Bal} (hp : constantCoeff p ≠ 0) (k : ℕ)
    (h : X^k ∣ p*f) : X^k ∣ f := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    have hx : X ∣ p*f := dvd_trans (dvd_pow_self _ (by omega : k+1 ≠ 0)) h
    rw [X_dvd_iff, map_mul] at hx
    obtain ⟨g,rfl⟩ := X_dvd_iff.mpr ((mul_eq_zero.mp hx).resolve_left hp)
    obtain ⟨u,hu⟩ := h
    rw [mul_left_comm, pow_succ', mul_assoc] at hu
    have he := mul_left_cancel₀ X_ne_zero hu
    rw [pow_succ']
    exact mul_dvd_mul_left X (ih ⟨u,he⟩)

theorem Polar.unique (hp : constantCoeff p ≠ 0)
    (h : Polar d p n ((X^d)^n*f)) : f = 0 := by
  induction n generalizing f with
  | zero => simpa [Polar] using h
  | succ n ih =>
    obtain ⟨a,r,ha,hr,he⟩ := h
    rw [pow_succ,mul_assoc] at he
    have hpr : (X^d)^n ∣ p*r := ⟨X^d*f-a,by rw [mul_sub,he]; ring⟩
    rw [← pow_mul] at hpr
    have hr' := cancel_power hp _ hpr
    rw [pow_mul] at hr'
    obtain ⟨u,rfl⟩ := hr'
    rw [ih hr,mul_zero,mul_zero,add_zero] at he
    have hu := mul_left_cancel₀ (pow_ne_zero n (pow_ne_zero d X_ne_zero)) he
    rw [← hu,drop_shift] at ha
    exact ha

theorem polar_iterate (p : Bal) (d j : ℕ) :
    Polar d p j (p^j - (X^d)^j * (transfer d p ^ j) 1) := by
  induction j with
  | zero => simp [Polar]
  | succ j ih =>
    let f := (transfer d p ^ j) 1
    have h := polar_low (p := p) j
      (show dropLow d (p*f-X^d*dropLow d (p*f)) = 0 by rw [map_sub,drop_shift,sub_self])
    rw [pow_succ' (transfer d p),mul_apply_eq_comp,transfer_apply]
    convert ih.raise.add h using 1
    dsimp [f]
    ring

end WeistAdjacent
