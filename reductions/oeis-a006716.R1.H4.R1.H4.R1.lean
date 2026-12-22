import OMAReductions.R_oeis_a006716_R1_H4_R1

/-!
For roots in [X,10X), X = 10^k, a leading block ⌊r²/X⌋ determines at most one r.
The leading and trailing blocks thus give at most 100 · 9^k candidate pairs.
All modes factoring through the lowest ⌊k/24⌋ digits together contribute
less than X/2 for k ≥ 576. The two remaining
inputs bound signed sums, split according to whether the character factors
through the lower ⌈k/2⌉ digits or needs higher digits as well.
-/
namespace OMA.R_oeis_a006716_R1_H4_R1_H4_R1

open Finset Filter OMA.R_oeis_a006716_R1

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
lemma padded : ∀ a ∈ ([1194521,3194521,6194521,8194521,694521,1694521,5694521,6694521,4994521,9994521,3295107,4295107,8295107,9295107,495107,1495107,5495107,6495107,1795107,4795107,6795107,9795107,1995107,3995107,6995107,8995107,2095729,7095729,395729,1395729,5395729,6395729,895729,3895729,5895729,8895729,1296179,6296179,1096729,3096729,6096729,8096729,4296729,9296729,2596729,3596729,7596729,8596729,1397462,6397462,3497462,4497462,8497462,9497462,3897462,8897462,997462,1997462,5997462,6997462,98038,3098038,5098038,8098038,598038,2598038,5598038,7598038,4098357,9098357,1198357,4198357,6198357,9198357,2698357,3698357,7698357,8698357,298512,3298512,5298512,8298512,798512,2798512,5798512,7798512,98643,4098643,5098643,9098643,1598643,3598643,6598643,8598643,3698643,8698643,1199229,4199229,6199229,9199229,3299229,4299229,8299229,9299229,699229,1699229,5699229,6699229,1799229,3799229,6799229,8799229,399788,4399788,5399788,9399788,2499788,7499788,1899788,2899788,6899788,7899788,4999788,9999788,399893,1399893,5399893,6399893,2899893,4899893,7899893,9899893,4999893,9999893,2499962,7499962,4999962,9999962,4999979,9999979,2499988,7499988,4999988,9999988,4999993,9999993,4999997,9999997,2499998,7499998,4999998,9999998,4999999,9999999] : List ℕ),
    a ^ 2 % 10000000 < 1000000 ∨ a ∈ ([3194521,8194521,694521,1694521,5694521,6694521,4295107,9295107,1495107,6495107,1795107,4795107,6795107,9795107,1995107,3995107,6995107,8995107,395729,1395729,5395729,6395729,3895729,8895729,1096729,6096729,2596729,3596729,7596729,8596729,4497462,9497462,1997462,6997462,98038,3098038,5098038,8098038,598038,2598038,5598038,7598038,1198357,4198357,6198357,9198357,3698357,8698357,298512,3298512,5298512,8298512,798512,2798512,5798512,7798512,4098643,9098643,1598643,3598643,6598643,8598643,4199229,9199229,3299229,4299229,8299229,9299229,699229,1699229,5699229,6699229,1799229,6799229,4399788,9399788,1899788,6899788,399893,5399893,2899893,4899893,7899893,9899893] : List ℕ) := by
  decide +kernel

lemma capacity (k C : ℕ) (S : Finset ℕ) (bound : ∀ b ∈ S, b < C * 10^k)
    (good : ∀ b ∈ S, ∀ j < k, b / 10^j % 10 = 1 ∨ b / 10^j % 10 = 4 ∨
      b / 10^j % 10 = 9) : S.card ≤ C * 3^k := by
  induction k generalizing S with
  | zero =>
    have sub : S ⊆ range C := fun b hb => mem_range.mpr (by simpa using bound b hb)
    simpa using card_le_card sub
  | succ k ih =>
    let T := S.image (fun b => b / 10)
    have ht : T.card ≤ C * 3^k := by
      apply ih
      · intro t h
        obtain ⟨b,hb,rfl⟩ := mem_image.mp h
        apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mpr
        simpa only [pow_succ, mul_assoc] using bound b hb
      · intro t h j hj
        obtain ⟨b,hb,rfl⟩ := mem_image.mp h
        simp only [Nat.div_div_eq_div_mul, ← pow_succ' (10 : ℕ)]
        exact good b hb (j+1) (by omega)
    let f := fun b : ℕ => (b / 10, b % 10)
    have inj : Function.Injective f := by
      intro a b h
      simp only [f, Prod.mk.injEq] at h
      omega
    have sub : S.image f ⊆ T ×ˢ ({1,4,9} : Finset ℕ) := by
      intro p hp
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hp
      refine mem_product.mpr ⟨mem_image_of_mem _ hb, ?_⟩
      simpa [f] using good b hb 0 (by omega)
    have h := card_le_card sub
    rw [card_image_of_injective _ inj, card_product,
      show ({1,4,9} : Finset ℕ).card = 3 by decide] at h
    rw [pow_succ, ← mul_assoc]
    exact h.trans (Nat.mul_le_mul_right _ ht)

lemma prefix_strict {X a b : ℕ} (hx : 0 < X) (ha : X ≤ a) (hab : a < b) :
    a^2 / X < b^2 / X := by
  have bigger : a^2 + X ≤ b^2 := by
    nlinarith [Nat.pow_le_pow_left (show a + 1 ≤ b by omega) 2]
  apply (Nat.le_div_iff_mul_le hx).mpr
  rw [Nat.succ_mul]
  exact (Nat.add_le_add_right (Nat.div_mul_le_self _ _) _).trans bigger

lemma decay {k : ℕ} (hk : 576 ≤ k) :
    2 * (10^(k/24) * (100 * 3^k * 3^k)) < (10:ℕ)^k := by
  have blocks (n : ℕ) (hn : 24 ≤ n) : 200 * 9^(24*n) < (10:ℕ)^(23*n) := by
    induction n, hn using Nat.le_induction with
    | base => decide +kernel
    | succ n _ ih =>
      rw [Nat.mul_succ, Nat.mul_succ 23, pow_add, pow_add 10]
      nlinarith only [ih, Nat.zero_le (9^(24*n))]
  let n := k/24
  let j := k%24
  have eq : k = 24*n+j := by dsimp [n,j]; omega
  have h := Nat.mul_lt_mul_of_pos_right (blocks n (by unfold n; omega))
    (show 0 < 10^(n+j) by positivity)
  have aux : 200 * 9^k * 10^n < (10:ℕ)^k := by
    rw [eq, pow_add, show 24*n+j = 23*n+(n+j) by omega, pow_add 10]
    refine lt_of_le_of_lt ?_ h
    rw [pow_add 10]
    calc
      _ ≤ 200 * (9^(24*n) * 10^j) * 10^n := by gcongr; norm_num
      _ = _ := by ring
  change 2 * (10^n * (100 * 3^k * 3^k)) < _
  rw [show (9:ℕ)^k = 3^k * 3^k by rw [← mul_pow]; rfl] at aux
  linarith only [aux]

lemma short_card (k : ℕ) :
    (univ.filter (fun h : ZMod (10^k) => h.val % 10^(k-k/24) = 0)).card ≤ 10^(k/24) := by
  let m := 10^(k-k/24)
  let S := univ.filter (fun h : ZMod (10^k) => h.val % m = 0)
  let f := fun h : ZMod (10^k) => h.val / m
  have recover : ∀ h ∈ S, m * f h = h.val := by
    intro h hh
    simpa only [(mem_filter.mp hh).2, zero_add] using Nat.mod_add_div h.val m
  have inj : Set.InjOn f (↑S) := by
    intro a ha b hb eq
    apply ZMod.val_injective
    rw [← recover a ha, ← recover b hb, eq]
  have sub : S.image f ⊆ range (10^(k/24)) := by
    intro t ht
    obtain ⟨a,_,rfl⟩ := mem_image.mp ht
    apply mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul (show 0 < m by unfold m; positivity)).mpr
    unfold m
    rw [← pow_add, Nat.add_sub_of_le (by omega : k/24 ≤ k)]
    exact a.val_lt
  simpa only [card_image_of_injOn inj, card_range] using card_le_card sub

lemma char_bound {X : ℕ} [NeZero X] (h : ZMod X) :
    (ZMod.stdAddChar h).re ≤ 1 := by
  apply (Complex.re_le_norm _).trans
  rw [ZMod.stdAddChar_apply, Circle.norm_coe]

lemma detect {X : ℕ} [NeZero X] (R B : Finset ℕ) (a : ℕ)
    (ha : a ∈ R) (hb : a^2 % X ∈ B) :
    (X : ℝ) ≤ ∑ h : ZMod X, ∑ r ∈ R, ∑ b ∈ B,
      (ZMod.stdAddChar (h * ((↑(r^2 : ℕ) : ZMod X) - (b : ZMod X)))).re := by
  let G := fun r b : ℕ => if (↑(r^2 : ℕ) : ZMod X) - (b : ZMod X) = 0 then (X : ℝ) else 0
  have pos : ∀ r b, 0 ≤ G r b := by
    intro r b
    unfold G
    split <;> positivity
  calc
    (X : ℝ) = G a (a^2 % X) := by simp [G, ZMod.natCast_mod]
    _ ≤ ∑ b ∈ B, G a b := single_le_sum (fun b _ => pos a b) hb
    _ ≤ ∑ r ∈ R, ∑ b ∈ B, G r b :=
      single_le_sum (f := fun r => ∑ b ∈ B, G r b)
        (fun r _ => sum_nonneg (fun b _ => pos r b)) ha
    _ = _ := by
      conv_rhs => rw [sum_comm]
      apply sum_congr rfl
      intro r _
      conv_rhs => rw [sum_comm]
      apply sum_congr rfl
      intro b _
      rw [← Complex.re_sum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar X), ZMod.card]
      unfold G
      split <;> simp

def H1 : Prop :=
  ∀ᶠ k : ℕ in atTop,
    let R := (Ico (10^k) (10 * 10^k)).filter fun r : ℕ =>
      r % 10000000 ∈ ([3194521,8194521,694521,1694521,5694521,6694521,4295107,9295107,1495107,6495107,1795107,4795107,6795107,9795107,1995107,3995107,6995107,8995107,395729,1395729,5395729,6395729,3895729,8895729,1096729,6096729,2596729,3596729,7596729,8596729,4497462,9497462,1997462,6997462,98038,3098038,5098038,8098038,598038,2598038,5598038,7598038,1198357,4198357,6198357,9198357,3698357,8698357,298512,3298512,5298512,8298512,798512,2798512,5798512,7798512,4098643,9098643,1598643,3598643,6598643,8598643,4199229,9199229,3299229,4299229,8299229,9299229,699229,1699229,5699229,6699229,1799229,6799229,4399788,9399788,1899788,6899788,399893,5399893,2899893,4899893,7899893,9899893] : List ℕ) ∧
        ∀ j ∈ range (k+2), 10^j ≤ r^2 / 10^k →
          r^2 / 10^k / 10^j % 10 = 1 ∨ r^2 / 10^k / 10^j % 10 = 4 ∨
          r^2 / 10^k / 10^j % 10 = 9
    let B := (range (10^k)).filter fun b =>
      ∀ j ∈ range k, b / 10^j % 10 = 1 ∨ b / 10^j % 10 = 4 ∨ b / 10^j % 10 = 9
    let F := fun h : ZMod (10^k) => ∑ r ∈ R, ∑ b ∈ B,
      (ZMod.stdAddChar (h * ((↑(r^2 : ℕ) : ZMod (10^k)) - (b : ZMod (10^k))))).re
    4 * (∑ h ∈ (univ.filter (fun h : ZMod (10^k) => ¬ h.val % 10^(k-k/24) = 0)) with h.val % 10^(k/2) = 0,
      F h) ≤ (10:ℝ)^k

def H2 : Prop :=
  ∀ᶠ k : ℕ in atTop,
    let R := (Ico (10^k) (10 * 10^k)).filter fun r : ℕ =>
      r % 10000000 ∈ ([3194521,8194521,694521,1694521,5694521,6694521,4295107,9295107,1495107,6495107,1795107,4795107,6795107,9795107,1995107,3995107,6995107,8995107,395729,1395729,5395729,6395729,3895729,8895729,1096729,6096729,2596729,3596729,7596729,8596729,4497462,9497462,1997462,6997462,98038,3098038,5098038,8098038,598038,2598038,5598038,7598038,1198357,4198357,6198357,9198357,3698357,8698357,298512,3298512,5298512,8298512,798512,2798512,5798512,7798512,4098643,9098643,1598643,3598643,6598643,8598643,4199229,9199229,3299229,4299229,8299229,9299229,699229,1699229,5699229,6699229,1799229,6799229,4399788,9399788,1899788,6899788,399893,5399893,2899893,4899893,7899893,9899893] : List ℕ) ∧
        ∀ j ∈ range (k+2), 10^j ≤ r^2 / 10^k →
          r^2 / 10^k / 10^j % 10 = 1 ∨ r^2 / 10^k / 10^j % 10 = 4 ∨
          r^2 / 10^k / 10^j % 10 = 9
    let B := (range (10^k)).filter fun b =>
      ∀ j ∈ range k, b / 10^j % 10 = 1 ∨ b / 10^j % 10 = 4 ∨ b / 10^j % 10 = 9
    let F := fun h : ZMod (10^k) => ∑ r ∈ R, ∑ b ∈ B,
      (ZMod.stdAddChar (h * ((↑(r^2 : ℕ) : ZMod (10^k)) - (b : ZMod (10^k))))).re
    4 * (∑ h ∈ (univ.filter (fun h : ZMod (10^k) => ¬ h.val % 10^(k-k/24) = 0)) with ¬ h.val % 10^(k/2) = 0,
      F h) ≤ (10:ℝ)^k

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8000 in
theorem main : H1 → H2 → OMA.R_oeis_a006716_R1_H4_R1.H4 := by
  intro h₁ h₂
  unfold H1 at h₁
  unfold H2 at h₂
  obtain ⟨K,hK⟩ := eventually_atTop.1 (h₁.and h₂)
  refine (Set.finite_Iio (10^(K+576) : ℕ)).subset ?_
  rintro a ⟨ha,ha₀,good⟩
  change a < 10^(K+576)
  by_contra! hlarge
  let k := Nat.log 10 a
  have hk : K+576 ≤ k := Nat.le_log_of_pow_le (by decide : 1 < 10) hlarge
  have hx : 0 < (10 : ℕ)^k := by positivity
  have lo : 10^k ≤ a := Nat.pow_log_le_self _ ha.ne'
  have hi : a < 10 * 10^k := by
    rw [← pow_succ']
    exact Nat.lt_pow_succ_log_self (by decide : 1 < 10) a
  have hs : 10^k ≤ a^2 := lo.trans (by nlinarith)
  have hc := (padded _ ha₀).resolve_left (by
    intro hz
    rw [← Nat.pow_mod] at hz
    have d := good _ (digit_mem (a^2) 6
      ((Nat.pow_le_pow_right (by decide : 0 < 10) (show 6 ≤ k by omega)).trans hs))
    change a^2 % 10^7 < 10^6 at hz
    rw [← low _ 6 7 (by decide), Nat.div_eq_of_lt hz] at d
    norm_num at d)
  let R := (Ico (10^k) (10 * 10^k)).filter fun r : ℕ =>
    r % 10000000 ∈ ([3194521,8194521,694521,1694521,5694521,6694521,4295107,9295107,1495107,6495107,1795107,4795107,6795107,9795107,1995107,3995107,6995107,8995107,395729,1395729,5395729,6395729,3895729,8895729,1096729,6096729,2596729,3596729,7596729,8596729,4497462,9497462,1997462,6997462,98038,3098038,5098038,8098038,598038,2598038,5598038,7598038,1198357,4198357,6198357,9198357,3698357,8698357,298512,3298512,5298512,8298512,798512,2798512,5798512,7798512,4098643,9098643,1598643,3598643,6598643,8598643,4199229,9199229,3299229,4299229,8299229,9299229,699229,1699229,5699229,6699229,1799229,6799229,4399788,9399788,1899788,6899788,399893,5399893,2899893,4899893,7899893,9899893] : List ℕ) ∧
      ∀ j ∈ range (k+2), 10^j ≤ r^2 / 10^k →
        r^2 / 10^k / 10^j % 10 = 1 ∨ r^2 / 10^k / 10^j % 10 = 4 ∨
        r^2 / 10^k / 10^j % 10 = 9
  let B := (range (10^k)).filter fun b =>
    ∀ j ∈ range k, b / 10^j % 10 = 1 ∨ b / 10^j % 10 = 4 ∨ b / 10^j % 10 = 9
  let F := fun h : ZMod (10^k) => ∑ r ∈ R, ∑ b ∈ B,
    (ZMod.stdAddChar (h * ((↑(r^2 : ℕ) : ZMod (10^k)) - (b : ZMod (10^k))))).re
  have ar : a ∈ R := by
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨lo,hi⟩,hc,?_⟩
    intro j _ hj
    rw [Nat.div_div_eq_div_mul, ← pow_add]
    apply good _ (digit_mem _ _ _)
    rw [pow_add, mul_comm]
    exact (Nat.le_div_iff_mul_le hx).mp hj
  have ab : a^2 % 10^k ∈ B := by
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hx),?_⟩
    intro j hj
    have hjk := mem_range.mp hj
    rw [low _ j k hjk]
    exact good _ (digit_mem _ _ ((Nat.pow_le_pow_right (by decide) hjk.le).trans hs))
  have cb : B.card ≤ 3^k := by
    rw [← one_mul (3^k)]
    apply capacity
    · intro b hb
      rw [one_mul]
      exact mem_range.mp (mem_filter.mp hb).1
    · exact fun b hb j hj => (mem_filter.mp hb).2 j (mem_range.mpr hj)
  have cr : R.card ≤ 100 * 3^k := by
    let p := fun r : ℕ => r^2 / 10^k
    have interval : ∀ r ∈ R, 10^k ≤ r ∧ r < 10 * 10^k :=
      fun r hr => mem_Ico.mp (mem_filter.mp hr).1
    have inj : Set.InjOn p (↑R) := by
      intro r hr s ht eq
      rcases lt_trichotomy r s with h|h|h
      · exact False.elim ((prefix_strict hx (interval r hr).1 h).ne eq)
      · exact h
      · exact False.elim ((prefix_strict hx (interval s ht).1 h).ne eq.symm)
    rw [← card_image_of_injOn inj]
    apply capacity
    · intro b hb
      obtain ⟨r,hr,rfl⟩ := mem_image.mp hb
      apply (Nat.div_lt_iff_lt_mul hx).mpr
      nlinarith only [Nat.pow_lt_pow_left (interval r hr).2 (by decide : 2 ≠ 0)]
    · intro b hb j hj
      obtain ⟨r,hr,rfl⟩ := mem_image.mp hb
      apply (mem_filter.mp hr).2.2 j (mem_range.mpr (by omega))
      apply (Nat.pow_le_pow_right (by decide : 0 < 10) hj.le).trans
      apply (Nat.le_div_iff_mul_le hx).mpr
      simpa only [sq] using Nat.pow_le_pow_left (interval r hr).1 2
  let S := univ.filter (fun h : ZMod (10^k) => h.val % 10^(k-k/24) = 0)
  have dc : 2 * (∑ h ∈ S, F h) < (10:ℝ)^k := by
    have bd : (∑ h ∈ S, F h) ≤ (S.card:ℝ) * ((R.card:ℝ) * B.card) := by
      calc
        _ ≤ ∑ _h ∈ S, ∑ _r ∈ R, ∑ _b ∈ B, (1:ℝ) := by
          exact sum_le_sum fun h _ => sum_le_sum fun r _ =>
            sum_le_sum fun b _ => char_bound _
        _ = _ := by simp
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left bd (by norm_num))
    have hn := lt_of_le_of_lt (Nat.mul_le_mul_left 2
      (Nat.mul_le_mul (show S.card ≤ 10^(k/24) from short_card k) (Nat.mul_le_mul cr cb)))
      (decay (show 576 ≤ k by omega))
    exact_mod_cast hn
  obtain ⟨hlo,hhi⟩ := hK k (by omega)
  change 4 * (∑ h ∈ (univ.filter (fun h : ZMod (10^k) => ¬ h.val % 10^(k-k/24) = 0)) with h.val % 10^(k/2) = 0,
    F h) ≤ (10:ℝ)^k at hlo
  change 4 * (∑ h ∈ (univ.filter (fun h : ZMod (10^k) => ¬ h.val % 10^(k-k/24) = 0)) with ¬ h.val % 10^(k/2) = 0,
    F h) ≤ (10:ℝ)^k at hhi
  have all : (10:ℝ)^k ≤ ∑ h, F h := by
    simpa only [F, Nat.cast_pow, Nat.cast_ofNat] using detect R B a ar ab
  have splitF := sum_filter_add_sum_filter_not
    (univ.filter (fun h : ZMod (10^k) => ¬ h.val % 10^(k-k/24) = 0))
    (fun h => h.val % 10^(k/2) = 0) F
  have full := sum_filter_add_sum_filter_not univ
    (fun h : ZMod (10^k) => h.val % 10^(k-k/24) = 0) F
  linarith only [all, splitF, full, dc, hlo, hhi]

end OMA.R_oeis_a006716_R1_H4_R1_H4_R1
