import OMAStatements.S_mo_464092
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Tactic.Linarith

private lemma exists_fixed_aux (p : ℕ) [hp : Fact p.Prime] (k : Type) [Field k] [CharP k p] :
    ∀ (n : ℕ) (G : Type) [Group G] [Fintype G],
      Fintype.card G = n →
      IsPGroup p G →
      ∀ (V : Type) [AddCommGroup V] [Module k V] [Nontrivial V]
        [DistribMulAction G V] [SMulCommClass G k V],
        ∃ v : V, v ≠ 0 ∧ ∀ g : G, g • v = v := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ _ hcard hG V _ _ _ _ _
    classical
    by_cases h1 : Fintype.card G ≤ 1
    · have hsub : Subsingleton G := Fintype.card_le_one_iff_subsingleton.mp h1
      obtain ⟨v, hv⟩ := exists_ne (0 : V)
      refine ⟨v, hv, fun g => ?_⟩
      rw [Subsingleton.elim g 1, one_smul]
    · have hnt : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      have hcnt : Nontrivial (Subgroup.center G) := hG.center_nontrivial
      obtain ⟨⟨z, hz_mem⟩, hz_ne⟩ := exists_ne (1 : Subgroup.center G)
      have hz1 : z ≠ 1 := fun h => hz_ne (Subtype.ext h)
      obtain ⟨m, hm⟩ := hG z
      let T : Module.End k V := {
        toFun := fun v => z • v
        map_add' := fun u v => smul_add z u v
        map_smul' := fun c v => smul_comm z c v
      }
      have hTpow : ∀ r : ℕ, ∀ v : V, (T ^ r) v = (z ^ r) • v := by
        intro r
        induction r with
        | zero => intro v; simp
        | succ r ihr =>
          intro v
          rw [pow_succ', Module.End.mul_apply, ihr, pow_succ', mul_smul]
          rfl
      have hTm : T ^ (p ^ m) = 1 := by
        refine LinearMap.ext fun v => ?_
        rw [hTpow (p ^ m) v, hm, one_smul]
        rfl
      have hcharEnd : CharP (Module.End k V) p :=
        charP_of_injective_algebraMap (R := k) (A := Module.End k V) (fun a b hab => by
          obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
          have hEq : a • v₀ = b • v₀ := by
            have := LinearMap.congr_fun hab v₀
            simpa [Algebra.algebraMap_eq_smul_one] using this
          have hsub : (a - b) • v₀ = 0 := by rw [sub_smul, hEq, sub_self]
          exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv₀)) p
      have hnilp : (T - 1) ^ (p ^ m) = 0 := by
        rw [sub_pow_char_pow_of_commute (p := p) (n := m) (h := Commute.one_right T),
          hTm, one_pow, sub_self]
      have hker_nontriv : ∃ v : V, v ≠ 0 ∧ z • v = v := by
        by_contra hno
        push Not at hno
        have hinj : Function.Injective (T - 1 : Module.End k V) := by
          rw [injective_iff_map_eq_zero]
          intro v hv
          by_contra hv0
          have hzv : z • v = v := sub_eq_zero.mp (by simpa [T] using hv)
          exact hno v hv0 hzv
        have hinj_pow : ∀ r : ℕ, Function.Injective ((T - 1 : Module.End k V) ^ r) := by
          intro r
          induction r with
          | zero => exact Function.injective_id
          | succ r ihr =>
            rw [pow_succ']
            exact hinj.comp ihr
        obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
        have h0 : ((T - 1) ^ (p ^ m)) v₀ = ((T - 1) ^ (p ^ m)) 0 := by
          rw [hnilp, LinearMap.zero_apply, LinearMap.zero_apply]
        exact hv₀ (hinj_pow (p ^ m) h0)
      let W : Submodule k V := LinearMap.ker (T - 1)
      have hW_mem : ∀ v : V, v ∈ W ↔ z • v = v := fun v => by
        simp only [W, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, T,
          LinearMap.coe_mk, AddHom.coe_mk, sub_eq_zero]
      have : Nontrivial W := by
        obtain ⟨v₀, hv₀, hzv₀⟩ := hker_nontriv
        exact ⟨⟨⟨v₀, (hW_mem v₀).mpr hzv₀⟩, 0, fun h => hv₀ (congrArg Subtype.val h)⟩⟩
      let N : Subgroup G := Subgroup.zpowers z
      have hN_le : N ≤ Subgroup.center G := Subgroup.zpowers_le.mpr hz_mem
      have : N.Normal := ⟨fun x hx g => by
        rw [(Subgroup.mem_center_iff.mp (hN_le hx) g), mul_inv_cancel_right]
        exact hx⟩
      have hcard_lt : Fintype.card (G ⧸ N) < n := by
        have hN_gt : 1 < Fintype.card N := by
          rw [Fintype.one_lt_card_iff]
          exact ⟨⟨z, Subgroup.mem_zpowers z⟩, 1, fun h => hz1 (congrArg Subtype.val h)⟩
        have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup N
        simp only [Nat.card_eq_fintype_card] at hmul
        have hpos : 0 < Fintype.card (G ⧸ N) := Fintype.card_pos
        nlinarith
      have hG_inv : ∀ (g : G) (w : W), g • (w : V) ∈ W := fun g w => by
        rw [hW_mem]
        have hcomm : z * g = g * z := (Subgroup.mem_center_iff.mp hz_mem g).symm
        rw [← mul_smul, hcomm, mul_smul, (hW_mem w.1).mp w.2]
      have hN_triv : ∀ (g : G), g ∈ N → ∀ (w : W), g • (w : V) = w.1 := by
        intro g hg w
        obtain ⟨r, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
        have hw : z • w.1 = w.1 := (hW_mem w.1).mp w.2
        have hzinv : z⁻¹ • w.1 = w.1 := by
          calc z⁻¹ • w.1 = z⁻¹ • (z • w.1) := by rw [hw]
            _ = w.1 := inv_smul_smul z w.1
        clear hg
        induction r with
        | zero => simp
        | succ r ihr =>
          rw [zpow_add_one, mul_smul, hw, ihr]
        | pred r ihr =>
          rw [zpow_sub_one, mul_smul, hzinv, ihr]
      let act : G ⧸ N → W → W := fun q w =>
        QuotientGroup.lift N
          ({ toFun := fun g =>
              { toFun := fun x : W => ⟨g • x.1, hG_inv g x⟩
                invFun := fun x : W => ⟨g⁻¹ • x.1, hG_inv g⁻¹ x⟩
                left_inv := fun x => Subtype.ext (inv_smul_smul g x.1)
                right_inv := fun x => Subtype.ext (smul_inv_smul g x.1) }
             map_one' := by ext x; simp
             map_mul' := fun g₁ g₂ => by ext x; simp [mul_smul] } : G →* Equiv.Perm W)
          (fun g hg => by ext x; exact hN_triv g hg x) q w
      let _ : DistribMulAction (G ⧸ N) W := {
        smul := act
        one_smul := fun w => by
          change act (QuotientGroup.mk 1) w = w
          apply Subtype.ext
          simp [act]
        mul_smul := fun q₁ q₂ w => by
          refine QuotientGroup.induction_on q₁ fun g₁ => ?_
          refine QuotientGroup.induction_on q₂ fun g₂ => ?_
          apply Subtype.ext
          change (g₁ * g₂) • w.1 = g₁ • (g₂ • w.1)
          exact mul_smul g₁ g₂ w.1
        smul_zero := fun q => by
          refine QuotientGroup.induction_on q fun g => ?_
          apply Subtype.ext
          change g • (0 : V) = 0
          exact smul_zero g
        smul_add := fun q u v => by
          refine QuotientGroup.induction_on q fun g => ?_
          apply Subtype.ext
          change g • (u.1 + v.1) = g • u.1 + g • v.1
          exact smul_add g u.1 v.1
      }
      have : SMulCommClass (G ⧸ N) k W := {
        smul_comm := fun q c w => by
          refine QuotientGroup.induction_on q fun g => ?_
          apply Subtype.ext
          change g • (c • w.1) = c • (g • w.1)
          exact smul_comm g c w.1
      }
      obtain ⟨w, hw_ne, hw_fix⟩ :=
        ih (Fintype.card (G ⧸ N)) hcard_lt (G ⧸ N) rfl (hG.to_quotient N) W
      refine ⟨w.1, fun h0 => hw_ne (Subtype.ext h0), fun g => ?_⟩
      exact congrArg Subtype.val (hw_fix (QuotientGroup.mk g))

theorem OMA.solution : type_of% @OMA.S_mo_464092.main := by
  intro p _ k _ _ G _ _ hG V _ _ _ _ _
  exact exists_fixed_aux p k (Fintype.card G) G rfl hG V
