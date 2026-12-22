import StackProduct
import RayGluing

/-!
# Gluing stacks

This module supports the finite homology argument for the orbit spaces in §2.1.
-/

noncomputable section
set_option autoImplicit false
namespace KingDimcaExperiment
open Set

variable {X ι : Type} [TopologicalSpace X] [Finite ι]

/-- Glue transports from a finite closed cover. Matching the sets of
source and target knots separately is enough. Neither the lengths of the lists nor their
multiplicities have to match on overlaps. -/
theorem closed_stack_transport (D : ι → Set X) (hd : ∀ i, IsClosed (D i))
    (cover : ∀ x, ∃ i, x ∈ D i) (k : ι → ℕ)
    (u v : ∀ i, Fin (k i) → D i → ℝ)
    (cu : ∀ i l, Continuous (u i l)) (cv : ∀ i l, Continuous (v i l))
    (mu : ∀ i x, Monotone fun l => u i l x) (mv : ∀ i x, Monotone fun l => v i l x)
    (same : ∀ i x l m, u i l x = u i m x ↔ v i l x = v i m x)
    (src : ∀ i j x (hi : x ∈ D i) (hj : x ∈ D j),
      (range fun l => u i l ⟨x, hi⟩) = range fun m => u j m ⟨x, hj⟩)
    (tgt : ∀ i j x (hi : x ∈ D i) (hj : x ∈ D j),
      (range fun l => v i l ⟨x, hi⟩) = range fun m => v j m ⟨x, hj⟩) :
    ∃ f : X → ℝ ≃o ℝ, Continuous (fun z : X × ℝ => f z.1 z.2) ∧
      Continuous (fun z : X × ℝ => (f z.1).symm z.2) ∧
      (∀ i (x : D i) l, f x.val (u i l x) = v i l x) ∧
      ∀ i (x : D i), GapInterpolation (range fun l => u i l x) (f x.val) := by
  classical
  choose g cg ci hg gi using fun i =>
    interpolating_stack_transport (u i) (v i) (cu i) (cv i) (mu i) (mv i) (same i)
  have im (i) (x : D i) :
      g i x '' (range fun l => u i l x) = range fun l => v i l x := by
    ext z
    constructor
    · rintro ⟨_, ⟨l, rfl⟩, rfl⟩
      exact ⟨l, (hg i x l).symm⟩
    · rintro ⟨l, rfl⟩
      exact ⟨_, mem_range_self l, hg i x l⟩
  choose c hc using fun x => cover x
  let f := fun x => g (c x) ⟨x, hc x⟩
  have local_eq (i) (x : D i) : f x.val = g i x := by
    let j := c x.val
    let y : D j := ⟨x.val, hc x.val⟩
    have eq : (range fun l => u j l y) = range fun m => u i m x :=
      src j i x.val y.property x.property
    have h := gi j y
    rw [eq] at h
    apply h.unique_of_image (gi i x) (finite_range _)
    rw [im i x, ← eq, im j y]
    exact tgt j i x.val y.property x.property
  refine ⟨f, continuous_parameter_paste D hd cover _ ?_,
    continuous_parameter_paste D hd cover _ ?_, ?_, ?_⟩
  · intro i
    exact (cg i).congr fun z => congrArg (fun a : ℝ ≃o ℝ => a z.2) (local_eq i z.1).symm
  · intro i
    exact (ci i).congr fun z => congrArg (fun a : ℝ ≃o ℝ => a.symm z.2) (local_eq i z.1).symm
  · intro i x l
    rw [local_eq i x]
    exact hg i x l
  · intro i x
    rw [local_eq i x]
    exact gi i x

end KingDimcaExperiment

#print axioms KingDimcaExperiment.closed_stack_transport
