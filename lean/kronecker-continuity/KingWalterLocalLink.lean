import KingWalterColumnRotation
import KingWalterLocalSection

/-! On a ball in the actual section chart, the punctured section induces
the inclusion map on singular homology. Its top linking pairing is one
for every choice of normalized generator. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace KingWalterExperiment
open Topology CategoryTheory AlgebraicTopology Module KingDimcaExperiment
open KroneckerOrdinarySingularEuler
open scoped ContinuousMap

variable {E K W A B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup K] [NormedSpace ℂ K] [NormedAddCommGroup W] [NormedSpace ℂ W]
  [TopologicalSpace A] [TopologicalSpace B]

theorem section_ball {P : B → W →ₗ[ℂ] W} {σ : B → W} {a : A} {f : A → B}
    {g : A → E} {N : E →L[ℝ] E} {τ : A → E →ₗ[ℂ] W}
    (h : sectionChart P σ a f g N τ) :
    ∃ d : ℝ, ∃ hd : 0 < d, ∃ b : Metric.ball (0 : E) d → B,
      IsOpenEmbedding b ∧ b ⟨0,Metric.mem_ball_self hd⟩ = f a ∧
      ∃ t : Metric.ball (0 : E) d → E →ₗ[ℂ] W,
        (∀ v, Continuous fun z => t z v) ∧ (∀ z, fixedFrame (P (b z)) (t z)) ∧
        ∀ z, σ (b z) = t z (N z.val) := by
  obtain ⟨hf,hg,ha,hc,ht,he,_⟩ := h
  obtain ⟨d,hd,hsub⟩ := Metric.isOpen_iff.mp hg.isOpen_range 0 ⟨a,ha⟩
  have hpre (z : Metric.ball (0 : E) d) : ∃ x, g x = z.val := hsub z.property
  choose u hu using hpre
  have ho : IsOpenEmbedding u := by
    apply IsOpenEmbedding.of_comp u hg
    rw [show g ∘ u = Subtype.val from funext hu]
    exact Metric.isOpen_ball.isOpenEmbedding_subtypeVal
  have hz : u ⟨0,Metric.mem_ball_self hd⟩ = a :=
    hg.injective ((hu _).trans ha.symm)
  refine ⟨d,hd,f ∘ u,hf.comp ho,congrArg f hz,τ ∘ u,
    fun v => (hc v).comp ho.continuous,fun z => ht (u z),?_⟩
  intro z
  exact (he (u z)).trans (congrArg (τ (u z)) (congrArg N (hu z)))

abbrev linkDomain (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (d : ℝ) :=
  normalComplement (Metric.ball (0 : E) d) (ContinuousLinearMap.id ℝ E)

theorem section_link_maps {P : B → W →ₗ[ℂ] W} {σ : B → W} {a : A} {f : A → B}
    {g : A → E × K} {τ : A → (E × K) →ₗ[ℂ] W}
    (h : sectionChart P σ a f g (incidenceNormal E K) τ) :
    ∃ d : ℝ, ∃ hd : 0 < d, ∃ b : Metric.ball (0 : E × K) d → B,
      IsOpenEmbedding b ∧ b ⟨0,Metric.mem_ball_self hd⟩ = f a ∧
      ∃ t : Metric.ball (0 : E × K) d → (E × K) →ₗ[ℂ] W,
        (∀ v, Continuous fun z => t z v) ∧ (∀ z, fixedFrame (P (b z)) (t z)) ∧
        ∃ i m : C(linkDomain (E × K) d,nonzeroVectors (E × K)),
          (∀ z, (i z).val = z.val) ∧
          (∀ z : linkDomain (E × K) d, σ (b ⟨z.val,z.property.1⟩) = t ⟨z.val,z.property.1⟩ (m z).val) ∧
          ∀ n, homologyMapQ (TopCat.ofHom m) n = homologyMapQ (TopCat.ofHom i) n ∧
            Function.Bijective (homologyMapQ (TopCat.ofHom m) n) := by
  obtain ⟨d,hd,b,ho,hb,t,hc,ht,he⟩ := section_ball h
  obtain ⟨i,m,hi,hm,hh⟩ := column_linking (Metric.ball (0 : E × K) d)
    (convex_ball _ _) Metric.isOpen_ball (Metric.mem_ball_self hd)
  refine ⟨d,hd,b,ho,hb,t,hc,ht,i,m,hi,?_,hh⟩
  intro z
  rw [hm]
  exact he _

theorem link_dual_rank [FiniteDimensional ℂ E] (hp : 0 < finrank ℂ E) :
    finrank ℚ (Dual ℚ (Homology (TopCat.of (nonzeroVectors E)) (finrank ℝ E - 1))) = 1 := by
  let n := finrank ℝ E - 1
  have hdim : finrank ℝ E = 2 * finrank ℂ E := by rw [finrank_real_of_complex]
  have hn : n ≠ 0 := by dsimp [n]; omega
  have he : finrank ℝ E = n + 1 := by dsimp [n]; omega
  have hr : PunctureRanks (nonzeroVectors E) (finrank ℝ E) :=
    normal_fiber_ranks (ContinuousLinearMap.id ℝ E) (fun v => ⟨v,rfl⟩)
      Set.univ convex_univ isOpen_univ (Set.mem_univ _)
  rw [he] at hr
  have hs : SphereRanks (nonzeroVectors E) n := hr
  let H := Homology (TopCat.of (nonzeroVectors E)) n
  let : FiniteDimensional ℚ H := hs.1.1 n
  change finrank ℚ (Dual ℚ H) = 1
  rw [Subspace.dual_finrank_eq]
  change betti (TopCat.of (nonzeroVectors E)) n = 1
  rw [hs.2]
  simp [hn]

theorem link_unit_pairing {d : ℝ} (i m : C(linkDomain E d,nonzeroVectors E))
    (n : ℕ) (h : homologyMapQ (TopCat.ofHom m) n = homologyMapQ (TopCat.ofHom i) n)
    (hb : Function.Bijective (homologyMapQ (TopCat.ofHom m) n))
    (μ : Dual ℚ (Homology (TopCat.of (nonzeroVectors E)) n)) (hμ : μ ≠ 0) :
    ∃ z, μ (homologyMapQ (TopCat.ofHom i) n z) = 1 ∧
      μ (homologyMapQ (TopCat.ofHom m) n z) = 1 := by
  have he : ∃ w, μ w ≠ 0 := by
    by_contra! hn
    exact hμ (LinearMap.ext hn)
  obtain ⟨w,hw⟩ := he
  obtain ⟨z,hz⟩ := hb.2 ((μ w)⁻¹ • w)
  refine ⟨z,?_⟩
  rw [← h,hz,map_smul,smul_eq_mul,inv_mul_cancel₀ hw]
  exact ⟨rfl,rfl⟩

end KingWalterExperiment
