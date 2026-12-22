import KroneckerReinekeBipartiteForms
import KroneckerReinekeBipartiteOrbit
import KroneckerReinekeKroneckerBundle

/-! The analytic projection for K(m,m). In the complete bipartite
sum indexed by (a,b), the source dimensions sum to b and the targets
sum to a. Neither individual positivity nor coprimality is required.

For the stable projection of Reineke (2008), §3.5, this module gives
the analytic principal bundle for the complete bipartite quiver. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace Reineke.Bipartite
open Module KroneckerPublishedModuli KroneckerFiniteQuiverHom KroneckerRingQuiverFamilies
variable {m : ℕ}
open KroneckerReflectionPairModel
variable {s t : Dim m}

open Reineke.Coordinates KroneckerOrdinarySingularEuler Topology

def packed (hs : 0 < total s) (ht : 0 < total t) (M : Matrices (data s t)) :
    Matrices (K s t) := ⟨pack M.val,stable_pack hs ht M.property⟩

theorem read_restrict {n : ℕ} (hs : 0 < total s) (ht : 0 < total t)
    (M : Matrices (data s t)) (f : Form (K s t) n) :
    readForm (restrictForm f) M = readForm f (packed hs ht M) :=
  eval_restrict M.val f.poly

open Reineke.Block in
theorem axis_visible (h : total s = 0 ∨ total t = 0) (M : Matrices (data s t)) :
    King.Visible M := by
  let e : Out (total t) (1*total s) ≃ Fin (total s) × Fin (total t) :=
    Fintype.equivOfCardEq (by simp [Out,Nat.mul_comm])
  let w : Coeff (m*m) (1*total s) (Fin (total t)) := 0
  let : IsEmpty (Out (total t) (1*total s)) := Fintype.card_eq_zero_iff.mp (by
    rcases h with h|h <;> simp [Out,h])
  let f : Form (K s t) 1 := detForm e w (by simp)
  refine ⟨1,Nat.one_pos,restrictForm f,?_⟩
  change value (D := data s t) (restrictPoly s t f.poly) M.val ≠ 0
  rw [eval_restrict]
  change value (D := K s t) (polynomial e w) (pack M.val) ≠ 0
  rw [value_det,Matrix.det_isEmpty]
  exact one_ne_zero

theorem visible (M : Matrices (data s t)) : King.Visible M := by
  by_cases h : total s = 0 ∨ total t = 0
  · exact axis_visible h M
  push Not at h
  have hs := Nat.pos_of_ne_zero h.1
  have ht := Nat.pos_of_ne_zero h.2
  obtain ⟨n,hn,f,hf⟩ := Kronecker.visible (packed hs ht M)
  exact ⟨n,hn,restrictForm f,by rw [read_restrict hs ht]; exact hf⟩

theorem separates (s t : Dim m) : SeparatesSemistable (data s t) := by
  intro M A hA ho
  by_cases h : total s = 0 ∨ total t = 0
  · exfalso
    apply ho
    refine ⟨1,?_⟩
    change gauge _ _ _ 1 M.val = A
    rw [gauge_one]
    funext e i j
    have hi : i.val < t e.1 := i.isLt
    have hj : j.val < s e.2 := j.isLt
    have l (d : Dim m) (k : Fin m) : d k ≤ total d :=
      Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    have h₁ := hi.trans_le (l t e.1)
    have h₂ := hj.trans_le (l s e.2)
    omega
  push Not at h
  have hs := Nat.pos_of_ne_zero h.1
  have ht := Nat.pos_of_ne_zero h.2
  obtain ⟨r,hd,hz,hn⟩ := Kronecker.separates (m*m) (total s) (total t)
    (packed hs ht M) (pack A) (semi_pack hs ht hA)
    (fun H => ho (reflect_orbit hs ht M.property H))
  refine ⟨⟨r.n,r.positive,restrictForm r.num,restrictForm r.den⟩,?_,?_,?_⟩
  · exact fun he => hd ((read_restrict hs ht M r.den).symm.trans he)
  · exact (read_restrict hs ht M r.num).trans hz
  · change value (D := data s t) (restrictPoly s t r.num.poly) A ≠ 0
    rw [eval_restrict]
    exact hn

def presentation (h : 0 < total s + total t) :
    Presentation (data s t) (King.moduli (data s t)) :=
  King.gitPresentation (nonzero h) (acyclic s t) (balanced s t) visible (separates s t)

theorem principal (h : 0 < total s + total t) :
    Bundle.Principal (data s t) (presentation h).project :=
  Bundle.principal _ (nonzero h)

theorem analytic_projection (h : 0 < total s + total t) :
    IsOpenQuotientMap (presentation h).project ∧
    ∀ M N, (presentation h).project M = (presentation h).project N ↔
      ∃ g : GroupAt (data s t), act (data s t) g M.val = N.val :=
  ⟨(principal h).1,(presentation h).fibers⟩

def comparison (h : 0 < total s + total t) :
    canonical (data s t) ≃ₜ King.moduli (data s t) := KroneckerPublishedModuli.Presentation.comparison (presentation h)

theorem euler_comparison (h : 0 < total s + total t) :
    ∃ H : Admissible (King.moduli (data s t)),
      ordinaryEuler (canonical (data s t)) (canonical_finite _) =
        ordinaryEuler (King.moduli (data s t)) H :=
  euler_transfer (presentation h) (canonical_finite _)

end Reineke.Bipartite
