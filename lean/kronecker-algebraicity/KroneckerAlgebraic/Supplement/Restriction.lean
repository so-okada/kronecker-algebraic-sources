import KroneckerAlgebraic.RootDebt
import KroneckerAlgebraic.CycleWalks
import KroneckerGeometricRestrictionClaims

/-! Lemma 3.17, Claim 4 of `kronecker-algebraic.tex`. Transfer the actual
colored prefix using the continuity project's closed interval theorem
and the occurrence interpretation of Definition 2.36 in RootDebt. -/
set_option autoImplicit false
noncomputable section
namespace KroneckerAlgebraic.Supplement
open KroneckerStack KroneckerPredecessor KroneckerPaperTraceBridge
open KroneckerPaperConnected RootDebt

private theorem path_guards {n j : ℕ} {d : ℤ} {E : ℕ → Edge} {p : Fin n → Fin n}
    (hz : Path E n j d) (hp : ValidThrough (sample E n) p n) :
    KroneckerCompatibility.PositiveH E 0 ∧ VerticalBalances (sample E n) p := by
  unfold RootDebt.Path at hz
  split at hz
  · obtain ⟨_, ⟨u, hu, hbal, hroot⟩, _⟩ := hz
    refine ⟨(fullRoot_rootComponent hu hroot).2.1, ?_⟩
    intro v hv
    rw [valid_unique _ _ _ hp hu v v.isLt hv]
    obtain ⟨z, hnode⟩ := fullRoot_owner_node hu hroot v hv
    exact hbal _ z hnode v hv rfl
  · obtain ⟨_, _, he, u, hu, _, hb, _⟩ := hz
    refine ⟨he, ?_⟩
    intro v hv
    rw [valid_unique _ _ _ hp hu v v.isLt hv]
    exact hb v hv

/-- Lemma 3.17, Claim 4, equation (3.28). The restriction has the same
colors, starts at a, ends at a+q modulo L, and has debt jq and surplus
equal to the ambient balance at q minus one. Both initial debt cases are
allowed. The zero debts are expressed as equality of grade and load. -/
theorem prefix_membership {m n j q L jq : ℕ} {d : ℤ} {W : Fin L → Bool}
    {a b : Fin L} {w : List (ColoredEdge m)} {p : Fin n → Fin n}
    (hw : w.length = n) (hwalk : Walk W a b w) (hz : Path (edges w) n j d)
    (hp : ValidThrough (sample (edges w) n) p n) (hq : 0 < q) (hqn : q < n)
    (hj : 0 < jq)
    (hroot : (edges w 0).grade - load (sample (edges w) n) p q ⟨0, by omega⟩ = jq)
    (hs : ∀ x : Fin n, 0 < x.val → x.val < q → IsHorizontal (sample (edges w) n) x →
      load (sample (edges w) n) p q x = (edges w x.val).grade) :
    (w.take q).length = q ∧ Walk W a (cycleAdvance a q) (w.take q) ∧
      Path (edges (w.take q)) q jq (balance (sample (edges w) n) q - 1) := by
  let U := sample (edges w) n
  let V := sample (edges (w.take q)) q
  let z : Fin n := ⟨0, by omega⟩
  let v : Fin n := ⟨q - 1, by omega⟩
  let ι : Fin q → Fin n := fun i => ⟨i.val, by omega⟩
  have hc : ClosedInterval U p z v := fun _ _ _ => Nat.zero_le _
  have hlen : q = restrictionLength z v := by simp [restrictionLength, z, v]; omega
  have hl : (w.take q).length = q := by simp [hw, Nat.min_eq_left hqn.le]
  have he (i : ℕ) (hi : i < q) : edges (w.take q) i = edges w i := by
    have ht : i < (w.take q).length := by omega
    have hn : i < w.length := by omega
    simp only [edges, List.getElem?_map, List.getElem?_eq_getElem ht,
      List.getElem?_eq_getElem hn, List.getElem_take]
  have hv (i : Fin q) : V i = U (ι i) := he i.val i.isLt
  obtain ⟨f, hf, _, hmap, hload, _, _⟩ :=
    closed_transport hc hp hlen V ι (fun i => (Nat.zero_add _).symm) hv
  have hbal (k : ℕ) (hk : k ≤ q) : balance V k = balance U k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [balance_succ V hk, balance_succ U (by omega), ih (by omega), hv]
  obtain ⟨hh, hg⟩ := path_guards hz hp
  refine ⟨hl, ?_, ?_⟩
  · obtain ⟨c, hc', _⟩ := (walk_append W a b (w.take q) (w.drop q)).mp (by simpa using hwalk)
    have hca := ((walk_iff_shape W a c _).mp hc').2
    rw [hl] at hca
    rwa [hca]
  · rw [RootDebt.Path, ite_eq_right hj.ne']
    refine ⟨hq, hj, ?_, f, hf, ?_, ?_, congrArg (fun x : ℤ => x - 1) (hbal q le_rfl)⟩
    · obtain ⟨g, hgp, hge⟩ := hh
      exact ⟨g, hgp, (he 0 hq).trans hge⟩
    · intro i hi
      change IsHorizontal V i at hi
      change load V f q i + _ = (V i).grade
      rw [hload q le_rfl, show z.val + q = q from Nat.zero_add _, hv]
      by_cases h : i.val = 0
      · have hi0 : ι i = z := Fin.ext h
        rw [ite_eq_left h, hi0]
        change load (sample (edges w) n) p q ⟨0, by omega⟩ + jq = (edges w 0).grade
        omega
      · have hi' : IsHorizontal U (ι i) := by
          unfold IsHorizontal at hi ⊢
          rw [← hv]
          exact hi
        rw [ite_eq_right h, Nat.add_zero]
        exact hs (ι i) (Nat.pos_of_ne_zero h) i.isLt hi'
    · intro i hi
      change ¬ IsHorizontal V i at hi
      have hi' : ¬ IsHorizontal U (ι i) := by
        unfold IsHorizontal at hi ⊢
        rw [← hv]
        exact hi
      have hb : baseline U (p (ι i)) ≤ balance U ((ι i).val + 1) := hg (ι i) hi'
      rw [← hmap i hi] at hb
      change baseline V (f i) ≤ balance V (i.val + 1)
      unfold baseline
      rw [hbal _ (f i).isLt, hbal _ i.isLt]
      exact hb

end KroneckerAlgebraic.Supplement
