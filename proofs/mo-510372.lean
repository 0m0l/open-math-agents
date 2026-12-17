import OMAStatements.S_mo_510372
open Filter
open scoped Topology
namespace OMA.Dyadic510372
abbrev Cyclic (n : ℕ) := ZMod (2^n)
def centered (n : ℕ) (j : Cyclic n) : ℤ :=
  if (2:ℤ)*j.val < ((2^n:ℕ):ℤ) then j.val else (j.val:ℤ)-((2^n:ℕ):ℤ)
noncomputable def pairing (n : ℕ) (a b : Cyclic n) : UnitAddCircle :=
  ZMod.toAddCircle (a*b)
lemma centered_small (n : ℕ) (z : ℤ) (hz : 2*|z| < ((2^n:ℕ):ℤ)) :
    centered n (z : Cyclic n) = z := by
  have hv : (z : Cyclic n).valMinAbs = z := by
    apply (ZMod.valMinAbs_spec (z : Cyclic n) z).2
    refine ⟨rfl, ?_, ?_⟩
    · linarith [neg_abs_le z]
    · linarith [le_abs_self z]
  have hhalf : 2*(z : Cyclic n).val ≠ 2^n := by
    intro he
    have ht := (ZMod.valMinAbs_mul_two_eq_iff (z : Cyclic n)).2 he
    rw [hv] at ht
    linarith [le_abs_self z]
  have hc : ((2:ℤ)*(z : Cyclic n).val < ((2^n:ℕ):ℤ)) ↔
      (z : Cyclic n).val ≤ (2^n)/2 := by omega
  calc
    _ = (z : Cyclic n).valMinAbs := by
      simp only [centered, ZMod.valMinAbs_def_pos, hc]
    _ = z := hv
lemma centered_eventual (z : ℤ) : ∀ᶠ n : ℕ in atTop, centered n (z : Cyclic n) = z := by
  have ht : Tendsto (fun n : ℕ => (2:ℤ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [ht.eventually (eventually_gt_atTop (2*|z|))] with n hn
  apply centered_small
  simpa using hn
lemma approximate (x : UnitAddCircle) : ∃ u : (n : ℕ) → Cyclic n,
    Tendsto (fun n => ZMod.toAddCircle (u n)) atTop (𝓝 x) := by
  let r : ℝ := AddCircle.equivIco 1 0 x
  have hr : 0 ≤ r := (AddCircle.equivIco 1 0 x).property.1
  let u : (n : ℕ) → Cyclic n := fun n => (⌊r*(2:ℝ)^n⌋₊ : Cyclic n)
  refine ⟨u, ?_⟩
  have ht : Tendsto (fun n : ℕ => (2:ℝ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hf := (tendsto_nat_floor_mul_div_atTop hr).comp ht
  have hco := (AddCircle.continuous_mk' (1:ℝ)).continuousAt.tendsto.comp hf
  have heq : (r : UnitAddCircle) = x := AddCircle.coe_equivIco
  change Tendsto (fun n : ℕ =>
    (((⌊r*(2:ℝ)^n⌋₊ : ℝ)/(2:ℝ)^n : ℝ) : UnitAddCircle))
      atTop (𝓝 (r : UnitAddCircle)) at hco
  rw [heq] at hco
  simpa only [u, ZMod.toAddCircle_natCast, Nat.cast_pow, Nat.cast_ofNat] using hco
lemma pairing_int (n : ℕ) (a : ℤ) (u : Cyclic n) :
    pairing n (a : Cyclic n) u = a • ZMod.toAddCircle u := by
  unfold pairing
  calc
    _ = ZMod.toAddCircle (a • u) := by rw [zsmul_eq_mul]
    _ = _ := (ZMod.toAddCircle : Cyclic n →+ UnitAddCircle).map_zsmul a u
lemma whole :
    (∀ a b : ℤ, ∀ᶠ n : ℕ in atTop,
      centered n (a : Cyclic n) = a ∧ centered n (b : Cyclic n) = b ∧
      centered n ((a : Cyclic n)+(b : Cyclic n)) = a+b) ∧
    ∀ x y : UnitAddCircle, ∃ u v : (n : ℕ) → Cyclic n,
      Tendsto (fun n => ZMod.toAddCircle (u n)) atTop (𝓝 x) ∧
      Tendsto (fun n => ZMod.toAddCircle (v n)) atTop (𝓝 y) ∧
      Tendsto (fun n => ZMod.toAddCircle (u n+v n)) atTop (𝓝 (x+y)) ∧
      ∀ a : ℤ, Tendsto (fun n => pairing n (a : Cyclic n) (u n)) atTop (𝓝 (a • x)) := by
  constructor
  · intro a b
    filter_upwards [centered_eventual a, centered_eventual b, centered_eventual (a+b)] with n ha hb hab
    exact ⟨ha,hb,by simpa only [Int.cast_add] using hab⟩
  · intro x y
    obtain ⟨u,hu⟩ := approximate x
    obtain ⟨v,hv⟩ := approximate y
    refine ⟨u,v,hu,hv,?_,?_⟩
    · simpa only [map_add] using hu.add hv
    · intro a
      simpa only [pairing_int] using hu.const_smul a
end OMA.Dyadic510372

theorem OMA.solution : type_of% @OMA.S_mo_510372.main := by
  exact OMA.Dyadic510372.whole
