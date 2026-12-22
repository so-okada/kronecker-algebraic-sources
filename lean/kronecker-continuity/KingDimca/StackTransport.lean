import GapInterpolation

/-!
# Transport of stacks

This module supports the finite homology argument for the orbit spaces in §2.1.
-/

noncomputable section
set_option autoImplicit false
namespace KingDimcaExperiment
open Set

variable {X : Type} [TopologicalSpace X]

/-- Transport all the sections at once, allowing the ordering to be weak
on the boundary as long as both lists have the same coincidences. -/
theorem interpolating_stack_transport {k : ℕ} (u v : Fin k → X → ℝ)
    (cu : ∀ i, Continuous (u i)) (cv : ∀ i, Continuous (v i))
    (mu : ∀ x, Monotone fun i => u i x) (mv : ∀ x, Monotone fun i => v i x)
    (same : ∀ x i j, u i x = u j x ↔ v i x = v j x) :
    ∃ f : X → ℝ ≃o ℝ, Continuous (fun z : X × ℝ => f z.1 z.2) ∧
      Continuous (fun z : X × ℝ => (f z.1).symm z.2) ∧ (∀ x i, f x (u i x) = v i x) ∧
      ∀ x, GapInterpolation (range fun i => u i x) (f x) := by
  induction k with
  | zero =>
    refine ⟨fun _ => OrderIso.refl ℝ, continuous_snd, continuous_snd, fun _ i => Fin.elim0 i, ?_⟩
    intro x
    have empty (a : ℝ) (h : a ∈ range fun i => u i x) : False := by
      obtain ⟨i, _⟩ := h
      exact Fin.elim0 i
    exact ⟨fun _ _ => rfl, fun a ha => (empty a ha).elim,
      fun a ha => (empty a ha).elim, fun a ha => (empty a ha).elim⟩
  | succ k ih =>
    cases k with
    | zero =>
      let f : X → ℝ ≃o ℝ := fun x =>
        { toFun := fun t => t + (v 0 x - u 0 x)
          invFun := fun t => t - (v 0 x - u 0 x)
          left_inv := fun _ => by ring
          right_inv := fun _ => by ring
          map_rel_iff' := by intro s t; exact add_le_add_iff_right _ }
      have c : Continuous (fun z : X × ℝ => v 0 z.1 - u 0 z.1) :=
        ((cv 0).sub (cu 0)).comp continuous_fst
      refine ⟨f, continuous_snd.add c, continuous_snd.sub c, ?_, ?_⟩
      · intro x i
        have hi : i = 0 := by omega
        rw [hi]
        change u 0 x + (v 0 x - u 0 x) = v 0 x
        ring
      · intro x
        have tr (a t : ℝ) : f x t = f x a + (t - a) := by
          change t + (v 0 x - u 0 x) = a + (v 0 x - u 0 x) + (t - a)
          ring
        constructor
        · intro h
          exact ((show (range fun i => u i x).Nonempty from ⟨_, mem_range_self 0⟩).ne_empty h).elim
        · exact fun a _ _ t _ => tr a t
        · exact fun a _ _ t _ => tr a t
        · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
          exact (h.ne (congrArg (fun l => u l x) (show i = j by omega))).elim
    | succ k =>
      obtain ⟨f, cf, cg, hf, hg⟩ := ih (fun i => u i.castSucc) (fun i => v i.castSucc)
        (fun i => cu _) (fun i => cv _)
        (fun x _ _ h => mu x (Fin.castSucc_le_castSucc_iff.mpr h))
        (fun x _ _ h => mv x (Fin.castSucc_le_castSucc_iff.mpr h))
        (fun x i j => same x _ _)
      let l := (Fin.last k).castSucc
      let r := Fin.last (k + 1)
      let p := v l
      let a := fun x => f x (u r x) - p x
      let b := fun x => v r x - p x
      have hp (x) : f x (u l x) = p x := hf x _
      have hl : l ≤ r := Fin.le_last _
      have ha (x) : 0 ≤ a x := sub_nonneg.mpr ((hp x).symm.le.trans ((f x).monotone (mu x hl)))
      have hb (x) : 0 ≤ b x := sub_nonneg.mpr (mv x hl)
      have hz (x) : a x = 0 ↔ b x = 0 := by
        unfold a b
        rw [sub_eq_zero, sub_eq_zero, ← hp x, (f x).injective.eq_iff, hp x]
        exact same x r l
      have cp : Continuous p := cv l
      have ca : Continuous a := (cf.comp (continuous_id.prodMk (cu r))).sub cp
      have cb : Continuous b := (cv r).sub cp
      let s := fun x => stretchIso (p x) (a x) (b x) (ha x) (hb x) (hz x)
      refine ⟨fun x => (f x).trans (s x), ?_, ?_, ?_, ?_⟩
      · have c : Continuous (fun z : X × ℝ => p z.1) := cp.comp continuous_fst
        exact c.add (continuous_gapStretch (ca.comp continuous_fst) (cb.comp continuous_fst)
          (cf.sub c) (fun z => hb z.1) (fun z => (hz z.1).mp))
      · have c : Continuous (fun z : X × ℝ => p z.1) := cp.comp continuous_fst
        exact cg.comp (continuous_fst.prodMk (c.add
          (continuous_gapStretch (cb.comp continuous_fst) (ca.comp continuous_fst)
            (continuous_snd.sub c) (fun z => ha z.1) (fun z => (hz z.1).mpr))))
      · intro x i
        change p x + gapStretch (a x) (b x) (f x (u i x) - p x) = v i x
        refine Fin.lastCases ?_ (fun j => ?_) i
        · change p x + gapStretch (a x) (b x) (a x) = v r x
          rw [gapStretch_right (ha x) (hz x).mp le_rfl, sub_self, add_zero]
          unfold b
          ring
        · have h : v j.castSucc x ≤ p x := mv x (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last j))
          rw [hf x j, gapStretch_left (ha x) (sub_nonpos.mpr h)]
          ring

      · intro x
        have eq : (range fun i => u i x) = insert (u r x)
            (range fun i : Fin (k + 1) => u i.castSucc x) := by
          ext t
          constructor
          · rintro ⟨i, rfl⟩
            refine Fin.lastCases ?_ (fun j => ?_) i
            · exact mem_insert _ _
            · exact mem_insert_of_mem _ (mem_range_self j)
          · intro ht
            rcases mem_insert_iff.mp ht with h | ⟨j, rfl⟩
            · exact ⟨r, h.symm⟩
            · exact ⟨j.castSucc, rfl⟩
        rw [eq]
        have top (t) (ht : t ∈ range fun i : Fin (k + 1) => u i.castSucc x) : t ≤ u l x := by
          obtain ⟨j, rfl⟩ := ht
          exact mu x (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last j))
        have hlx : u l x ∈ range fun i : Fin (k + 1) => u i.castSucc x :=
          ⟨Fin.last k, rfl⟩
        have ha' : a x = f x (u r x) - f x (u l x) := by
          unfold a
          rw [hp]
        have h := (hg x).append hlx top (mu x hl) (ha x) (hb x) (hz x) ha'
        rw [hp x] at h
        exact h

theorem ordered_stack_transport {k : ℕ} (u v : Fin k → X → ℝ)
    (cu : ∀ i, Continuous (u i)) (cv : ∀ i, Continuous (v i))
    (mu : ∀ x, Monotone fun i => u i x) (mv : ∀ x, Monotone fun i => v i x)
    (same : ∀ x i j, u i x = u j x ↔ v i x = v j x) :
    ∃ f : X → ℝ ≃o ℝ, Continuous (fun z : X × ℝ => f z.1 z.2) ∧
      Continuous (fun z : X × ℝ => (f z.1).symm z.2) ∧ ∀ x i, f x (u i x) = v i x := by
  obtain ⟨f, cf, cg, hf, _⟩ := interpolating_stack_transport u v cu cv mu mv same
  exact ⟨f, cf, cg, hf⟩

end KingDimcaExperiment

#print axioms KingDimcaExperiment.interpolating_stack_transport
#print axioms KingDimcaExperiment.ordered_stack_transport
