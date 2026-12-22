import KroneckerBLMMRTowerStep
import KroneckerBLMMRTowerVector
import KroneckerBLMMRTowerLines
import KroneckerBLMMRTowerContinuous

/-!
# Local representatives for a moving line in the tail

On each affine chart, choose a vector representing the line and a
change of basis sending the chosen coordinate vector to it. Extending
this change to both arms and applying its inverse to the central tuple
produces the desired local representative.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace BLMMRPrimitive.Flags.Tower

variable {m : ℕ} {R : Finset Label} {K : Cut} {t : Bool}

def Realizes (i : Rest R K t) (C : Rep m R)
    (l : lines (Fintype.card (Rest R K t))) (A : Rep m R) : Prop :=
  ∃ (g : Gauge R) (hg : Keeps K g), Inter g A.val C.val ∧
    lineOf (α := Rest R K t) ⟨direction i g, direction_ne i hg⟩ = l

private theorem continuous_inverse_action {X : Type} [TopologicalSpace X]
    (f : X → ((Rest R K t → ℂ) ≃ₗ[ℂ] (Rest R K t → ℂ)))
    (hf : Continuous (fun p : X × (Rest R K t → ℂ) => f p.1 p.2))
    (hi : Continuous (fun p : X × (Rest R K t → ℂ) => (f p.1).symm p.2))
    (a : X → Rep m R) (ha : Continuous a) :
    Continuous (fun x => act (inv (extendTail (f x))) (a x)) := by
  refine continuous_act (fun x => inv (extendTail (f x))) a ?_ ?_ ha
  · intro s
    simp only [inv_extendTail]
    exact continuous_extendTail (fun x => (f x).symm) hi s
  · intro s
    exact continuous_extendTail f hf s

theorem realizes_local {X : Type} [TopologicalSpace X] (i : Rest R K t)
    (a : X → Rep m R) (ha : Continuous a) (z : X × lines (Fintype.card (Rest R K t))) :
    ∃ O : Set (X × lines (Fintype.card (Rest R K t))), IsOpen O ∧ z ∈ O ∧
      ∃ r : O → Rep m R, Continuous r ∧ ∀ u, Realizes i (a u.val.1) u.val.2 (r u) := by
  obtain ⟨V,j,hV,hz,v,hv,hj,hl⟩ := lineOf_sections (Rest R K t) z.2
  obtain ⟨G,hG,hc,hc'⟩ := vector_family i j
  let O : Set (X × lines (Fintype.card (Rest R K t))) := Prod.snd ⁻¹' V
  let b : O → V := fun u => ⟨u.val.2, u.property⟩
  have hb : Continuous b := continuous_subtypeVal.snd.subtype_mk _
  let y : O → {w : Rest R K t → ℂ // w j ≠ 0} := fun u => ⟨(v (b u)).val, hj (b u)⟩
  have hy : Continuous y := (hv.comp hb).subtypeVal.subtype_mk _
  let f := fun u : O => G (y u)
  have hf : Continuous (fun p : O × (Rest R K t → ℂ) => f p.1 p.2) :=
    hc.comp ((hy.comp continuous_fst).prodMk continuous_snd)
  have hi : Continuous (fun p : O × (Rest R K t → ℂ) => (f p.1).symm p.2) :=
    hc'.comp ((hy.comp continuous_fst).prodMk continuous_snd)
  let r : O → Rep m R := fun u => act (inv (extendTail (f u))) (a u.val.1)
  have hr : Continuous r :=
    continuous_inverse_action f hf hi (fun u => a u.val.1) (ha.comp continuous_subtypeVal.fst)
  refine ⟨O,hV.preimage continuous_snd,hz,r,hr,?_⟩
  intro u
  refine ⟨extendTail (f u), keeps_extendTail (f u), ?_, ?_⟩
  · exact (inter_act (inv (extendTail (f u))) (a u.val.1)).inv
  · refine Eq.trans ?_ (hl (b u))
    apply congrArg (lineOf (α := Rest R K t))
    apply Subtype.ext
    change readTail K (extendTail (f u) t (axis i)) = (v (b u)).val
    rw [read_extendTail, read_axis]
    exact hG (y u)

end BLMMRPrimitive.Flags.Tower
end
