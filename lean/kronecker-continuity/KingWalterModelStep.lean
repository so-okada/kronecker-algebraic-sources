import KingWalterModelExtension

/-! One degree of the cochain homotopy on standard models. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace KingWalterExperiment
open CategoryTheory AlgebraicTopology KroneckerOrdinarySingularEuler Module
open DifferentialGeometry.Homology KingDimcaExperiment
open CategoryTheory.Limits

variable {A : TopCat.{0}}

def modelCompatible (T : CochainFamily A) : Prop :=
  overNatural T ∧
  (∀ B f c, T B f (differentialQ B c) = differentialQ B (T B f c)) ∧
  (∀ B f, T B f (unitCochain B) = 0)

def belowDegree (T : CochainFamily A) (k : ℕ) : Prop :=
  ∀ B f c i, i < k → T B f c i = 0

theorem model_factor {B : TopCat.{0}} [ContractibleSpace B]
    (v : Dual ℚ (AllCochains B))
    (hv : ∀ c, differentialQ B c = 0 → v c = 0) :
    ∃ b : Dual ℚ (AllCochains B), b (unitCochain B) = 0 ∧
      ∀ c, b (differentialQ B c) = v c := by
  obtain ⟨b,hb⟩ := factor_dual (differentialQ B) v (fun c h => hv c h)
  let p := Classical.choice (inferInstance : Nonempty B)
  let τ : simplicesQ B 0 := (B.toSSetObjEquiv _).symm (ContinuousMap.const _ p)
  let e : Dual ℚ (AllCochains B) :=
    { toFun := fun c => simplexValue B c τ
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  refine ⟨b - b (unitCochain B) • e,?_,?_⟩
  · change b (unitCochain B) - b (unitCochain B) * simplexValue B (unitCochain B) τ = 0
    rw [unit_vertex,mul_one,sub_self]
  · intro c
    change b (differentialQ B c) - b (unitCochain B) * 0 = _
    rw [mul_zero,sub_zero,hb]

theorem d_below {B : TopCat.{0}} (k : ℕ) (c : AllCochains B)
    (h : ∀ i, i < k → c i = 0) : differentialQ B c k = 0 := by
  cases k with
  | zero => rfl
  | succ k =>
    change (c k).comp ((ratChains B).d (k+1) k).hom = 0
    rw [h k (Nat.lt_succ_self k)]
    rfl

theorem model_step (T : CochainFamily A) (ht : modelCompatible T)
    (k : ℕ) (hk : belowDegree T k) :
    ∃ H : CochainFamily A, overNatural H ∧ (∀ B f, H B f (unitCochain B) = 0) ∧
      belowDegree H k ∧ ∀ B f c, H B f (differentialQ B c) k = T B f c k := by
  have aux (i : ℕ) (f : simplexFactor i ⟶ A) :
      ∃ b : Dual ℚ (AllCochains (simplexFactor i)),
        b (unitCochain (simplexFactor i)) = 0 ∧
        (i < k → b = 0) ∧ (i = k → ∀ c, b (differentialQ _ c) =
          simplexValue _ (T _ f c) (modelId i)) := by
    by_cases h : i = k
    · subst i
      let B := simplexFactor k
      let : ContractibleSpace B := simplexFactor_contractible k
      let v : Dual ℚ (AllCochains B) :=
        { toFun := fun c => simplexValue B (T B f c) (modelId k)
          map_add' := by intro c d; rw [map_add]; rfl
          map_smul' := by intro r c; rw [map_smul]; rfl }
      have hv (c : AllCochains B) (hc : differentialQ B c = 0) : v c = 0 := by
        obtain ⟨r,e,he⟩ := model_closed c hc
        have h₁ : T B f c = differentialQ B (T B f e) := by
          rw [← ht.2.1,he,map_sub,map_smul,ht.2.2,smul_zero,sub_zero]
        change T B f c k (generatorQ B (modelId k) (1 : ℚ)) = 0
        rw [h₁,d_below k _ (hk B f e)]
        rfl
      obtain ⟨b,hb,hc⟩ := model_factor v hv
      exact ⟨b,hb,fun h => (lt_irrefl _ h).elim,fun _ => hc⟩
    · exact ⟨0,rfl,fun _ => rfl,fun e => (h e).elim⟩
  choose L hL using aux
  refine ⟨extendModels L,extendModels_natural L,?_,?_,?_⟩
  · intro B f
    apply simplex_extQ
    intro i σ
    change simplexValue B (modelAction L B f (unitCochain B)) σ = 0
    rw [modelAction_value,pullC_unit]
    exact (hL i _).1
  · intro B f c i hi
    apply cochain_degree_ext (c := modelAction L B f c) (d := 0) i
    intro σ
    rw [modelAction_value,(hL i _).2.1 hi]
    rfl
  · intro B f c
    apply cochain_degree_ext (c := modelAction L B f (differentialQ B c)) (d := T B f c) k
    intro σ
    rw [modelAction_value,pullC_d,(hL k _).2.2 rfl,← ht.1,model_eval]

end KingWalterExperiment
