import KroneckerRWDiagonalAction

/-! For a fixed stable representation, two integer gradings for the
same arrow weights differ by a single translation at all vertices. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace TorusLocalization.Grading
open Module KroneckerFiniteQuiverHom

variable {V A : Type} {s t : A → V} {d : V → ℕ}
    {R : Representation s t d} {w : A → ℤ}

section
variable (G : Grading R w) (v : V) (f : End ℂ (Space (d v))) (eigen : ℤ → ℂ)
  (h : ∀ i, G.part v i ≤ f.eigenspace (eigen i))
include h

theorem eigenvalue_index {μ : ℂ} (hμ : f.HasEigenvalue μ) : ∃ i, eigen i = μ := by
  by_contra hn
  have hd : Disjoint (f.eigenspace μ) (⨆ i, G.part v i) := by
    apply (f.eigenspaces_iSupIndep μ).mono_right
    exact iSup_le fun i => le_iSup₂_of_le (eigen i) (fun hi => hn ⟨i,hi⟩) (h i)
  rw [G.total] at hd
  exact hμ (bot_unique (hd le_rfl le_top))

theorem part_eq (hi : Function.Injective eigen) (n : ℤ) :
    G.part v n = f.eigenspace (eigen n) := by
  let W := ⨆ j, ⨆ (_ : j ≠ n), G.part v j
  have hd : Disjoint (f.eigenspace (eigen n)) W := by
    apply (f.eigenspaces_iSupIndep (eigen n)).mono_right
    exact iSup₂_le fun j hj => le_iSup₂_of_le (eigen j) (hi.ne hj) (h j)
  have ht : G.part v n ⊔ W = ⊤ := by
    apply top_unique
    rw [← G.total v]
    refine iSup_le fun j => ?_
    by_cases hj : j = n
    · rw [hj]
      exact le_sup_left
    · exact le_trans (le_iSup₂_of_le j hj le_rfl : G.part v j ≤ W) le_sup_right
  refine le_antisymm (h n) ?_
  intro x hx
  have hsum : x ∈ G.part v n ⊔ W := by rw [ht]; exact Submodule.mem_top
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hsum
  have he : z ∈ f.eigenspace (eigen n) := by
    simpa only [add_sub_cancel_left] using (f.eigenspace (eigen n)).sub_mem hx (h n hy)
  have hz0 : z = 0 := (disjoint_iff_inf_le.mp hd) (show z ∈ f.eigenspace (eigen n) ⊓ W from ⟨he,hz⟩)
  rwa [hz0, add_zero]

end

/-- The scalar ambiguity from Schur's lemma is exactly a degree shift. -/
theorem translation [Fintype V] {θ : V → ℤ} (hR : Stable θ R) (hd : ∃ v, 0 < d v)
    (G H : Grading R w) : ∃ r : ℤ, ∀ v n, G.part v n = H.part v (n+r) := by
  obtain ⟨c,hc⟩ := covariant_unique hR hd (G.covariant two) (H.covariant two)
  have hg (v : V) (i : ℤ) : G.part v i ≤ (G.diag two v).eigenspace ((2 : ℂ)^i) :=
    fun _ hx => End.mem_eigenspace_iff.mpr (G.diag_part two v i hx)
  have hh (v : V) (j : ℤ) : H.part v j ≤ (G.diag two v).eigenspace (c * (2 : ℂ)^j) := by
    intro x hx
    apply End.mem_eigenspace_iff.mpr
    have he : G.diag two v x = c • H.diag two v x := hc v x
    exact he.trans ((congrArg (fun y => c • y) (H.diag_part two v j hx)).trans
      (smul_smul c (two.val ^ j) x))
  obtain ⟨v,hv⟩ := hd
  let : Nonempty (Fin (d v)) := ⟨⟨0,hv⟩⟩
  obtain ⟨μ,hμ⟩ := End.exists_eigenvalue (G.diag two v)
  obtain ⟨i,hi⟩ := G.eigenvalue_index v _ (fun n => (2 : ℂ)^n) (hg v) hμ
  obtain ⟨j,hj⟩ := H.eigenvalue_index v _ (fun n => c*(2 : ℂ)^n) (hh v) hμ
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  have hn : c ≠ 0 := by
    intro he
    rw [he, zero_mul] at hj
    exact zpow_ne_zero i h2 (hi.trans hj.symm)
  have hs (n : ℤ) : c * (2 : ℂ)^(n+(j-i)) = 2^n := by
    rw [show n+(j-i) = j+(n-i) by omega, zpow_add₀ h2, ← mul_assoc, hj, ← hi,
      ← zpow_add₀ h2, show i + (n-i) = n by omega]
  refine ⟨j-i, fun u n => ?_⟩
  rw [G.part_eq u _ (fun l => (2 : ℂ)^l) (hg u) powers_injective n,
      H.part_eq u _ (fun l => c*(2 : ℂ)^l) (hh u)
        (fun _ _ h => powers_injective (mul_left_cancel₀ hn h)) (n+(j-i)), hs]

end TorusLocalization.Grading
