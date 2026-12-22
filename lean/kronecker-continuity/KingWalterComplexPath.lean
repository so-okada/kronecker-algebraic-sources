import KingWalterProductFiber
import KingWalterLocalLink
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-! Invariance of the suspended puncture under any complex frame
change. A complex line between two frames has only finitely many
singular parameters. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace KingWalterExperiment
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Module
open DifferentialGeometry.Homology KingDimcaExperiment KroneckerOrdinarySingularEuler
open scoped unitInterval

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

def exceptionalParameters (e : V ≃ₗ[ℂ] V) : Set ℂ :=
  {t | ∃ v : V, v ≠ 0 ∧ v + t • (e v - v) = 0}

theorem exceptional_finite (e : V ≃ₗ[ℂ] V) : (exceptionalParameters e).Finite := by
  let f : Module.End ℂ V := e.toLinearMap - LinearMap.id
  apply ((Module.End.finite_spectrum f).image (fun a : ℂ => -a⁻¹)).subset
  rintro t ⟨v,hv,h⟩
  have ht : t ≠ 0 := by
    rintro rfl
    rw [zero_smul,add_zero] at h
    exact hv h
  have h' : t • f v = -v := eq_neg_of_add_eq_zero_right h
  have he : f v = (-t⁻¹) • v := by
    rw [neg_smul,← smul_neg,← h',inv_smul_smul₀ ht]
  have hh : f.HasEigenvalue (-t⁻¹) :=
    Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr he,hv⟩
  exact ⟨-t⁻¹,hh.mem_spectrum,by simp⟩

theorem complex_frame_path (e : V ≃ₗ[ℂ] V) :
    ∃ γ : Path (0 : ℂ) 1, ∀ t : I, ∀ v : V, v ≠ 0 → v + γ t • (e v - v) ≠ 0 := by
  have hd : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; norm_num
  have hc := Set.Countable.isPathConnected_compl_of_one_lt_rank hd (exceptional_finite e).countable
  have h₀ : (0 : ℂ) ∈ (exceptionalParameters e)ᶜ := by
    rintro ⟨v,hv,h⟩
    rw [zero_smul,add_zero] at h
    exact hv h
  have h₁ : (1 : ℂ) ∈ (exceptionalParameters e)ᶜ := by
    rintro ⟨v,hv,h⟩
    rw [one_smul,add_comm,sub_add_cancel] at h
    exact hv (e.injective (h.trans (map_zero e).symm))
  obtain ⟨γ,hγ⟩ := hc.joinedIn _ h₀ _ h₁
  exact ⟨γ,fun t v hv h => hγ t ⟨v,hv,h⟩⟩

abbrev suspendedFiber (V : Type) [NormedAddCommGroup V] :=
  {p : V × ℝ // p.1 ≠ 0 ∨ p.2 ≠ 0}

def changeSuspension (e : V ≃ₗ[ℂ] V) :
    TopCat.of (suspendedFiber V) ⟶ TopCat.of (suspendedFiber V) :=
  TopCat.ofHom ⟨fun p => ⟨(e p.val.1,p.val.2),p.property.imp_left (fun h h' =>
    h (e.injective (h'.trans (map_zero e).symm)))⟩,
    ((e.toContinuousLinearEquiv.continuous.comp continuous_subtypeVal.fst).prodMk
      continuous_subtypeVal.snd).subtype_mk _⟩

theorem suspension_frame_homotopy (e : V ≃ₗ[ℂ] V) :
    (ContinuousMap.id (suspendedFiber V)).Homotopic (changeSuspension e).hom := by
  obtain ⟨γ,hγ⟩ := complex_frame_path e
  let v := fun p : I × suspendedFiber V => p.2.val.1
  let r := fun p : I × suspendedFiber V => p.2.val.2
  let u := fun p : I × suspendedFiber V => (v p + γ p.1 • (e (v p) - v p),r p)
  have hv : Continuous v := (continuous_subtypeVal.comp continuous_snd).fst
  have hr : Continuous r := (continuous_subtypeVal.comp continuous_snd).snd
  have hu : Continuous u := (hv.add ((γ.continuous.comp continuous_fst).smul
    ((e.toContinuousLinearEquiv.continuous.comp hv).sub hv))).prodMk hr
  have hn (p : I × suspendedFiber V) : (u p).1 ≠ 0 ∨ (u p).2 ≠ 0 :=
    p.2.property.imp_left (hγ p.1 _)
  refine ⟨{ toFun := fun p => ⟨u p,hn p⟩
            continuous_toFun := hu.subtype_mk _
            map_zero_left := ?_
            map_one_left := ?_ }⟩
  · intro p
    apply Subtype.ext
    change u (0,p) = p.val
    simp [u,v,r]
  · intro p
    apply Subtype.ext
    change u (1,p) = (e p.val.1,p.val.2)
    simp [u,v,r]

theorem suspension_frame_homology (e : V ≃ₗ[ℂ] V) (n : ℕ)
    (z : Homology (TopCat.of (suspendedFiber V)) n) :
    inducedQ (changeSuspension e) n z = z := by
  rw [← inducedQ_homotopic (𝟙 (TopCat.of (suspendedFiber V))) (changeSuspension e) (suspension_frame_homotopy e),inducedQ_id]

end KingWalterExperiment
