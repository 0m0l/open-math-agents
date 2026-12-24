import OMAReductions.R_Erdos425_erdos_425_parts_i_R1

/-!
# Geometric progressions and large square divisors in weak multiplicative Sidon sets

The strict-pair and all-pair conventions were compared by @flash631 (desk note
814279). To lower the error, discard a square-divisible part in dyadic bands,
then control the remaining progressions by their reduced ratios.
-/

open Erdos425 Finset Filter
open scoped Topology

namespace OMA.R_Erdos425_erdos_425_parts_i_R1_H1_R2

lemma ratio_rigid {A : Finset ℕ} (hA : PairProductDistinct A) {a b c d : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hab : a < b) (hcd : c < d) (he : a*d = b*c) :
    a = c ∨ a = d ∨ b = c := by
  by_cases had : a = d
  · exact Or.inr (.inl had)
  by_cases hbc : b = c
  · exact Or.inr (.inr hbc)
  left
  rcases lt_or_gt_of_ne had with hl|hl <;> rcases lt_or_gt_of_ne hbc with hr|hr
  · exact ((hab.ne (hA ha hd hb hc hl hr he).1)).elim
  · exact (hA ha hd hc hb hl hr (by rw [he, mul_comm b])).1
  · have h := (hA hd ha hb hc hl hr (by rw [mul_comm d, he])).2
    exact h
  · exact ((hcd.ne (hA hd ha hc hb hl hr (by rw [mul_comm d, he, mul_comm b])).1.symm)).elim

/-- An increasing three-term progression is unique at a prescribed ratio. -/
lemma one_progression {A : Finset ℕ} (hA : PairProductDistinct A)
    {a b c d e f u v : ℕ} (hu : 0 < u)
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hd : d ∈ A) (he : e ∈ A) (hf : f ∈ A)
    (hab : a < b) (hbc : b < c) (hde : d < e) (hef : e < f)
    (he₁ : a*v = b*u) (he₂ : b*v = c*u)
    (he₃ : d*v = e*u) (he₄ : e*v = f*u) : b = e := by
  have hcross {x y z t : ℕ} (hx : x*v = y*u) (hz : z*v = t*u) : x*t = y*z := by
    apply Nat.eq_of_mul_eq_mul_right hu
    calc
      _ = x*(t*u) := by ring
      _ = y*z*u := by rw [← hz, show x*(z*v) = (x*v)*z by ring, hx]; ring
  have h₁ := ratio_rigid hA ha hb he hf hab hef (hcross he₁ he₄)
  have h₂ := ratio_rigid hA hd he hb hc hde hbc (hcross he₃ he₂)
  omega

/-- Express the larger endpoint as a multiple of the square of the
denominator of the descending ratio. -/
lemma square_factor {a b c : ℕ} (ha : 0 < a) (hab : a < b)
    (he : a*c = b*b) :
    ∃ u v : ℕ, 0 < u ∧ u < v ∧ a*v = b*u ∧ b*v = c*u ∧ v^2 ∣ c := by
  let g := a.gcd b
  let u := a/g
  let v := b/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have hcop : u.Coprime v := Nat.coprime_div_gcd_div_gcd hg
  have ea : g*u = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have eb : g*v = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have hu : 0 < u := Nat.pos_of_ne_zero (by intro h; rw [h, mul_zero] at ea; omega)
  have huv : u < v := by
    rw [← Nat.mul_lt_mul_left hg, ea, eb]
    exact hab
  have h₁ : a*v = b*u := by rw [← ea, ← eb]; ring
  have h₂ : b*v = c*u := by
    apply Nat.eq_of_mul_eq_mul_left ha
    calc
      _ = (a*v)*b := by ring
      _ = a*(c*u) := by rw [h₁, ← mul_assoc a c u, he]; ring
  refine ⟨u,v,hu,huv,h₁,h₂,?_⟩
  apply ((hcop.symm.pow_left 2).pow_right 2).dvd_of_dvd_mul_right
  refine ⟨a, ?_⟩
  calc
    c*u^2 = (c*u)*u := by ring
    _ = v^2*a := by rw [← h₂, show b*v*u = (b*u)*v by ring, ← h₁]; ring

/-- Once large square factors have been removed, erase the centers of the
remaining progressions. The second coordinate of each reduced ratio is
bounded, and a given ratio cannot occur twice. -/
lemma small_ratios {A : Finset ℕ} {t : ℕ} (hA : PairProductDistinct A)
    (hp : ∀ a ∈ A, 0 < a) (hs : ∀ a ∈ A, ∀ v : ℕ, v^2 ∣ a → v ≤ t) :
    ∃ B : Finset ℕ, B ⊆ A ∧ A.card ≤ B.card + t^2 ∧
      (∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B, a ≤ b → c ≤ d →
        a*b = c*d → a = c ∧ b = d) := by
  classical
  let E := A.filter (fun b => ∃ a ∈ A, ∃ c ∈ A, a < b ∧ b < c ∧ a*c = b*b)
  have hrep : ∀ b ∈ E, ∃ u v : ℕ, 0 < u ∧ u < v ∧ v ≤ t ∧
      ∃ a ∈ A, ∃ c ∈ A, a < b ∧ b < c ∧ a*v = b*u ∧ b*v = c*u := by
    intro b hb
    obtain ⟨_, a, ha, c, hc, hab, hbc, he⟩ := mem_filter.mp hb
    obtain ⟨u,v,hu,huv,h₁,h₂,hd⟩ := square_factor (hp a ha) hab he
    exact ⟨u,v,hu,huv,hs c hc v hd,a,ha,c,hc,hab,hbc,h₁,h₂⟩
  choose! U V hUV using hrep
  have hcard : E.card ≤ t^2 := by
    have hu : E.card ≤ ((Icc 1 t) ×ˢ (Icc 1 t)).card := by
      apply card_le_card_of_injOn (fun b => (U b, V b))
      · intro b hb
        obtain ⟨hl,hlt,hr,_⟩ := hUV b hb
        exact mem_product.mpr ⟨mem_Icc.mpr ⟨hl, hlt.le.trans hr⟩,mem_Icc.mpr ⟨le_trans hl hlt.le,hr⟩⟩
      · intro b hb e he h
        obtain ⟨hu,_,_,a,ha,c,hc,hab,hbc,h₁,h₂⟩ := hUV b hb
        obtain ⟨_,_,_,d,hd,f,hf,hde,hef,h₃,h₄⟩ := hUV e he
        have hU : U b = U e := congrArg Prod.fst h
        have hV : V b = V e := congrArg Prod.snd h
        rw [← hU, ← hV] at h₃ h₄
        exact one_progression hA hu ha (mem_filter.mp hb).1 hc hd (mem_filter.mp he).1 hf
          hab hbc hde hef h₁ h₂ h₃ h₄
    simpa [card_product,Nat.card_Icc,pow_two] using hu
  have sub : E ⊆ A := filter_subset _ _
  have rem : ∀ b ∈ A \ E, ∀ a ∈ A, ∀ c ∈ A, a < c → a*c ≠ b*b := by
    intro b hb a ha c hc hac he
    obtain ⟨hbA,hn⟩ := mem_sdiff.mp hb
    apply hn
    have hl : a < b := by
      by_contra! h
      exact (Nat.mul_lt_mul_of_pos_left hac (hp a ha)).not_ge
        (he.symm ▸ Nat.mul_le_mul h h : a*c ≤ a*a)
    have hr : b < c := by
      by_contra! h
      have hm := Nat.mul_lt_mul_of_pos_right hac (hp c hc)
      exact hm.not_ge (he.symm ▸ Nat.mul_le_mul h h : c*c ≤ a*c)
    exact mem_filter.mpr ⟨hbA,a,ha,c,hc,hl,hr,he⟩
  refine ⟨A \ E, sdiff_subset, ?_, ?_⟩
  · have := card_sdiff_add_card_eq_card sub
    omega
  intro a ha b hb c hc d hd hab hcd he
  have haA := (mem_sdiff.mp ha).1
  have hbA := (mem_sdiff.mp hb).1
  have hcA := (mem_sdiff.mp hc).1
  have hdA := (mem_sdiff.mp hd).1
  rcases hab.eq_or_lt with rfl|hab
  · rcases hcd.eq_or_lt with rfl|hcd
    · have eq : a = c := by nlinarith
      exact ⟨eq,eq⟩
    · exact (rem _ ha _ hcA _ hdA hcd he.symm).elim
  rcases hcd.eq_or_lt with rfl|hcd
  · exact (rem _ hc _ haA _ hbA hab he).elim
  exact hA haA hbA hcA hdA hab hcd he

/-- Full product uniqueness, including squares, restricted to the core
whose square divisors have bounded roots. -/
def H1 : Prop :=
  let t := fun n : ℕ => 2^(Nat.log 16 n + 1)
  ∃ G : ℕ → ℕ, (∀ n, IsGreatest {m : ℕ | ∃ A : Finset ℕ,
      A ⊆ Icc 1 n ∧ (∀ a ∈ A, ∀ v : ℕ, v^2 ∣ a → v ≤ t n) ∧
      (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a ≤ b → c ≤ d →
        a*b = c*d → a = c ∧ b = d) ∧ A.card = m} (G n)) ∧
    ∃ L : ℝ, Tendsto (fun n : ℕ =>
      ((G n : ℝ) - (Nat.primeCounting n : ℝ)) /
      ((n : ℝ)^((3 : ℝ)/4) * (Real.log n)^(-(3 : ℝ)/2))) atTop (𝓝 L)

/-- One square-divisor band. Choose one factorization per element and
count the ordered wedges at its cofactor in the resulting rectangle-free graph. -/
def H2 : Prop := ∀ T V : ℕ, 0 < T → T ≤ V → ∀ A : Finset ℕ,
  A ⊆ Icc 1 (T^4) → PairProductDistinct A →
  (∀ a ∈ A, ∃ v : ℕ, V < v ∧ v ≤ 2*V ∧ v^2 ∣ a) → A.card ≤ 3*T^2

lemma remove_bands (hb : H2) {T : ℕ} (ht : 0 < T)
    {A : Finset ℕ} (ha : A ⊆ Icc 1 (T^4)) (hA : PairProductDistinct A) (k : ℕ) :
    ∃ B : Finset ℕ, B ⊆ A ∧ A.card ≤ B.card + k*(3*T^2) ∧
      (∀ a ∈ B, ∀ v : ℕ, v^2 ∣ a → v ≤ T * 2^k → v ≤ T) := by
  classical
  induction k with
  | zero => exact ⟨A,Subset.rfl,by simp,fun a _ v _ hv => by simpa using hv⟩
  | succ k ih =>
    obtain ⟨B,hB,hc,hs⟩ := ih
    let V := T*2^k
    let D := B.filter (fun a => ∃ v : ℕ, V < v ∧ v ≤ 2*V ∧ v^2 ∣ a)
    have hDB : D ⊆ B := filter_subset _ _
    have hDA := hDB.trans hB
    have hDV : D.card ≤ 3*T^2 := by
      apply hb T V ht (Nat.le_mul_of_pos_right _ (by positivity)) D (hDA.trans ha)
      · exact fun _ _ _ _ h₁ h₂ h₃ h₄ =>
          hA (hDA h₁) (hDA h₂) (hDA h₃) (hDA h₄)
      · exact fun _ h => (mem_filter.mp h).2
    refine ⟨B \ D, sdiff_subset.trans hB, ?_, ?_⟩
    · rw [Nat.succ_mul]
      have := card_sdiff_add_card_eq_card hDB
      omega
    · intro a hp v hd hv
      obtain ⟨haB, hn⟩ := mem_sdiff.mp hp
      rw [show T*2^(k+1) = 2*V by unfold V; ring] at hv
      rcases lt_or_ge V v with hl|hl
      · exact (hn (mem_filter.mpr ⟨haB,v,hl,hv,hd⟩)).elim
      · exact hs a haB v hd hl

lemma full_core (hb : H2) {m n : ℕ} (h : n ≤ (2^m)^4)
    {A : Finset ℕ} (ha : A ⊆ Icc 1 n) (hA : PairProductDistinct A) :
    ∃ B : Finset ℕ, B ⊆ A ∧
      (∀ b ∈ B, ∀ v : ℕ, v^2 ∣ b → v ≤ 2^m) ∧
      (∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B, a ≤ b → c ≤ d →
        a*b = c*d → a = c ∧ b = d) ∧
      A.card ≤ B.card + (3*m+1)*(2^m)^2 := by
  have ha' : A ⊆ Icc 1 ((2^m)^4) := ha.trans (Icc_subset_Icc (le_refl _) h)
  obtain ⟨C,hC,hsize,hcut⟩ := remove_bands hb (by positivity) ha' hA m
  have hpos (a : ℕ) (h : a ∈ C) : 0 < a := (mem_Icc.mp (ha (hC h))).1
  have hc (a : ℕ) (hc : a ∈ C) (v : ℕ) (hd : v^2 ∣ a) : v ≤ 2^m := by
    apply hcut a hc v hd
    have hv := (Nat.le_of_dvd (hpos a hc) hd).trans (mem_Icc.mp (ha' (hC hc))).2
    by_contra! he
    have hh := Nat.pow_lt_pow_left he (by decide : (2:ℕ) ≠ 0)
    rw [show ((2:ℕ)^m*2^m)^2 = (2^m)^4 by ring] at hh
    omega
  have hc' : PairProductDistinct C :=
    fun _ _ _ _ h₁ h₂ h₃ h₄ => hA (hC h₁) (hC h₂) (hC h₃) (hC h₄)
  obtain ⟨B,hB,hsize',hfull⟩ := small_ratios hc' hpos hc
  refine ⟨B,hB.trans hC,fun a hba => hc a (hB hba),hfull,?_⟩
  calc
    A.card ≤ B.card + (2^m)^2 + m*(3*(2^m)^2) := hsize.trans (Nat.add_le_add_right hsize' _)
    _ = _ := by ring

lemma upper_power (n : ℕ) : n ≤ (2^(Nat.log 16 n+1))^4 := by
  rw [← pow_mul, mul_comm, pow_mul]
  exact (Nat.lt_pow_succ_log_self (by decide : 1 < 16) n).le

lemma error_bound {n : ℕ} (hn : 16 ≤ n) :
    let m := Nat.log 16 n + 1
    ((↑((3*m+1)*(2^m)^2 : ℕ)) : ℝ) ≤
      28 / Real.log 16 * Real.log n * (n:ℝ)^((1:ℝ)/2) := by
  let k := Nat.log 16 n
  have hn0 : 0 < n := by omega
  have hpow : 16^k ≤ n := Nat.pow_log_le_self 16 hn0.ne'
  have hk : 1 ≤ k := by
    by_contra! h
    have hh := Nat.lt_pow_succ_log_self (by decide : 1 < 16) n
    have he : Nat.log 16 n = 0 := by change k = 0; omega
    rw [he] at hh
    norm_num at hh
    omega
  have hp : (16:ℝ)^k ≤ (n:ℝ) := by exact_mod_cast hpow
  have hlog := Real.log_le_log (by positivity) hp
  rw [Real.log_pow] at hlog
  have h16 : 0 < Real.log 16 := Real.log_pos (by norm_num)
  have hx : ((2:ℝ)^(k+1))^2 ≤ 4*(n:ℝ)^((1:ℝ)/2) := by
    rw [← Real.sqrt_eq_rpow]
    have hs : (4:ℝ)^k ≤ Real.sqrt n := by
      rw [Real.le_sqrt (by positivity) (by positivity), ← pow_mul, mul_comm k, pow_mul]
      norm_num
      exact hp
    rw [pow_succ (2:ℝ) k]
    have hf : (4:ℝ)^k = (2^k : ℝ)^2 := by
      rw [← pow_mul, mul_comm k, pow_mul]
      norm_num
    rw [hf] at hs
    nlinarith
  have hy : 3*((k:ℝ)+1)+1 ≤ 7/Real.log 16 * Real.log n := by
    have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
    rw [div_mul_eq_mul_div, le_div_iff₀ h16]
    nlinarith [mul_le_mul_of_nonneg_right hk' h16.le]
  dsimp only
  push_cast
  calc
    _ ≤ (7/Real.log 16 * Real.log n) * (4*(n:ℝ)^((1:ℝ)/2)) :=
      mul_le_mul hy hx (by positivity) ((show (0:ℝ) ≤ 3*((k:ℝ)+1)+1 by positivity).trans hy)
    _ = _ := by ring

lemma negligible_loss :
    Tendsto (fun n : ℕ =>
      let m := Nat.log 16 n + 1
      (↑((3*m+1)*(2^m)^2 : ℕ) : ℝ) /
        ((n:ℝ)^((3:ℝ)/4) * (Real.log n)^(-(3:ℝ)/2))) atTop (𝓝 0) := by
  have hlog := isLittleO_log_rpow_rpow_atTop ((5:ℝ)/2) (by norm_num : (0:ℝ) < 1/4)
  have h := (hlog.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop).const_mul
    (28/Real.log 16)
  rw [mul_zero] at h
  apply squeeze_zero' _ _ h
  · filter_upwards [eventually_ge_atTop 16] with n hn
    have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    dsimp only
    positivity
  · filter_upwards [eventually_ge_atTop 16] with n hn
    have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    refine (div_le_div_of_nonneg_right (error_bound hn) (by positivity)).trans_eq ?_
    dsimp only [Function.comp_apply]
    rw [show (n:ℝ)^((3:ℝ)/4) = (n:ℝ)^((1:ℝ)/2) * (n:ℝ)^((1:ℝ)/4) by
          rw [← Real.rpow_add hn0]; norm_num,
        show Real.log n ^ ((5:ℝ)/2) = Real.log n * Real.log n ^ ((3:ℝ)/2) by
          rw [show (5:ℝ)/2 = 1+3/2 by norm_num, Real.rpow_add hl, Real.rpow_one],
        show -(3:ℝ)/2 = -((3:ℝ)/2) by ring, Real.rpow_neg hl.le]
    field_simp

theorem main : H1 → H2 → OMA.R_Erdos425_erdos_425_parts_i_R1.H1 := by
  classical
  rintro ⟨G,hG,L,hL⟩ hb
  let E (n : ℕ) := (3*(Nat.log 16 n+1)+1)*(2^(Nat.log 16 n+1))^2
  have both (n : ℕ) : G n ≤ pairProductExtremal n ∧ pairProductExtremal n ≤ G n + E n := by
    constructor
    · obtain ⟨A,ha,_,hf,he⟩ := (hG n).1
      have hw : PairProductDistinct A :=
        fun a b c d h₁ h₂ h₃ h₄ h₅ h₆ => hf a h₁ b h₂ c h₃ d h₄ h₅.le h₆.le
      apply Nat.le_findGreatest
      · rw [← he]
        simpa using card_le_card ha
      · exact ⟨A,ha,hw,he⟩
    · have hmax : ∃ A : Finset ℕ, A ⊆ Icc 1 n ∧ PairProductDistinct A ∧
          A.card = pairProductExtremal n := by
        -- Source: https://github.com/lefttosolve2/open-math-agents/blob/32210f69717de44efbf5b21e57bcaf801604b723/reductions/Erdos425.erdos_425.parts.i.R2.lean (maximal_witness)
        apply Nat.findGreatest_spec (P := fun j => ∃ A : Finset ℕ,
          A ⊆ Icc 1 n ∧ PairProductDistinct A ∧ A.card = j) (Nat.zero_le n)
        exact ⟨∅,empty_subset _,by simp [PairProductDistinct],rfl⟩
      obtain ⟨A,ha,hw,he⟩ := hmax
      obtain ⟨B,hB,hs,hf,hc⟩ := full_core hb (upper_power n) ha hw
      have hbg : B.card ≤ G n := (hG n).2 ⟨B,hB.trans ha,hs,hf,rfl⟩
      rw [← he]
      exact hc.trans (Nat.add_le_add_right hbg _)
  refine ⟨L, ?_⟩
  have hu := hL.add negligible_loss
  rw [add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hu
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact sub_le_sub (by exact_mod_cast (both n).1) (le_refl _)
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    dsimp only [Pi.add_apply]
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have he : (pairProductExtremal n : ℝ) ≤ (G n : ℝ) + (E n : ℝ) := by
      exact_mod_cast (both n).2
    unfold E at he
    linarith only [he]

end OMA.R_Erdos425_erdos_425_parts_i_R1_H1_R2
