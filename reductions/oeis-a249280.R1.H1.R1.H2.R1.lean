import OMAReductions.R_oeis_a249280_R1_H1_R1

-- Reduction oeis-a249280.R1.H1.R1.H2.R1 of step oeis-a249280.R1.H1.R1.H2
-- Credit: @Falcury

namespace OMA.R_oeis_a249280_R1_H1_R1_H2_R1

/-!
After at most thirteen steps every positive input reaches a multiple of
eleven in one of six classes. The leading two digits of this multiple
are determined by its last digit up to one carry.
-/

open OMA.S_oeis_a249280

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/121509022149bc1c0a65b8a47ece6de353cf11ae/reductions/oeis-a401895.R1.lean#L55-L65 (via LTS Wiki)
lemma rev11_list (ds : List ℕ) :
    ((Nat.ofDigits 10 ds.reverse : ℕ) : ZMod 11) =
      -(-1 : ZMod 11)^ds.length * (Nat.ofDigits 10 ds : ℕ) := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have ten : (10 : ZMod 11) = -1 := by decide
    rw [Nat.ofDigits_reverse_cons, Nat.ofDigits_cons]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [ih, ten, List.length_cons, pow_succ]
    ring

lemma multiple_step (n : ℕ) (h : 11 ∣ n ∨ (Nat.digits 10 n).length % 2 = 0) :
    11 ∣ revAdd n := by
  rw [← ZMod.natCast_eq_zero_iff]
  unfold revAdd
  rw [Nat.cast_add, rev11_list, Nat.ofDigits_digits]
  rcases h with hn | he
  · rw [← ZMod.natCast_eq_zero_iff] at hn
    simp [hn]
  · have e : Even (Nat.digits 10 n).length := Nat.even_iff.mpr he
    rw [e.neg_one_pow]
    ring

-- Endpoint and carry calculations adapted from Reverse249.decimal_compression_results.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/121509022149bc1c0a65b8a47ece6de353cf11ae/reductions/oeis-a249280.R1.lean#L91-L574 (via LTS Wiki)
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 6000 in
lemma reach (n : ℕ) (hn : 0 < n) :
    ∃ k ≤ 13, let y := revAdd^[k] n
              11 ∣ y ∧ (y%10 ≤ 3 ∨ y%10 = 7 ∨ y%10 = 8) ∧
              ∃ j : ℕ, y%10+10 ≤ y/10^j ∧ y/10^j ≤ y%10+11 := by
  let rev (x : ℕ) : ℕ := Nat.ofDigits 10 (Nat.digits 10 x).reverse

  let carry (x w : ℕ) : ℕ := (x%10^w+rev x%10^w)/10^w

  have digit_carry_lt_two (a b k : ℕ) :
      (a % 10^k + b % 10^k) / 10^k < 2 := by
    apply (Nat.div_lt_iff_lt_mul (by positivity)).2
    have ha := Nat.mod_lt a (show 0 < 10^k by positivity)
    have hb := Nat.mod_lt b (show 0 < 10^k by positivity)
    omega

  have revAdd_length_le (x : ℕ) :
      (Nat.digits 10 (revAdd x)).length ≤ (Nat.digits 10 x).length+1 := by
    apply (Nat.digits_length_le_iff (by decide : 1<10) _).2
    have h := Nat.lt_base_pow_length_digits (m:=x) (by decide : 1<10)
    have hr := Nat.ofDigits_lt_base_pow_length (b:=10) (l:=(Nat.digits 10 x).reverse)
      (by decide) (fun z hz => Nat.digits_lt_base (by decide) (List.mem_reverse.mp hz))
    rw [List.length_reverse] at hr
    unfold revAdd
    rw [pow_succ]
    omega

  let endSum (x : ℕ) : ℕ := x/10^((Nat.digits 10 x).length-1)+x%10

  have decimal_ends (x : ℕ) (hx : 0<x) :
      0 < x/10^((Nat.digits 10 x).length-1) ∧
      x/10^((Nat.digits 10 x).length-1)<10 ∧
      rev x%10 = x/10^((Nat.digits 10 x).length-1) ∧
      rev x/10^((Nat.digits 10 x).length-1) = x%10 := by
    have endpoints (w : List ℕ) (hw : w ≠ []) (hd : ∀z∈w,z<10) :
        Nat.ofDigits 10 w%10 = w.head hw ∧ Nat.ofDigits 10 w / 10^(w.length-1) = w.getLast hw := by
      constructor
      · obtain ⟨y,t,rfl⟩ := List.exists_cons_of_ne_nil hw
        rw [Nat.ofDigits_cons, Nat.add_mul_mod_self_left]
        simpa using Nat.mod_eq_of_lt (hd y (by simp))
      · have hlow : Nat.ofDigits 10 w.dropLast < 10^w.dropLast.length :=
          Nat.ofDigits_lt_base_pow_length (by decide) (fun z hz => hd z (List.mem_of_mem_dropLast hz))
        conv_lhs => lhs; rw [← List.dropLast_append_getLast hw, Nat.ofDigits_append,Nat.ofDigits_singleton]
        rw [←List.length_dropLast,Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlow, Nat.zero_add]
    have hw : Nat.digits 10 x ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hx.ne'
    have ⟨low,high⟩ := endpoints (Nat.digits 10 x) hw (fun _ hz => Nat.digits_lt_base (by decide) hz)
    rw [Nat.ofDigits_digits] at low high
    have ⟨lowR,highR⟩ := endpoints (Nat.digits 10 x).reverse (by simpa using hw)
      (fun _ hz => Nat.digits_lt_base (by decide) (List.mem_reverse.mp hz))
    rw [List.head_reverse] at lowR
    rw [List.getLast_reverse, List.length_reverse] at highR
    rw [high]
    exact ⟨Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero 10 hx.ne'),
      Nat.digits_lt_base (by decide) (List.getLast_mem _),lowR,highR.trans low.symm⟩

  have end_sum_lt (x : ℕ) (hx : 0<x) : endSum x<19 := by
    have hb := (decimal_ends x hx).2.1
    have hm := Nat.mod_lt x (by decide : 0<10)
    unfold endSum
    omega

  let target (y : ℕ) : Prop := 11 ∣ y ∧ (y%10 ≤ 3 ∨ y%10 = 7 ∨ y%10 = 8) ∧
    ∃ j : ℕ, y%10+10 ≤ y/10^j ∧ y/10^j ≤ y%10+11
  let score (s : ℕ) :=
    ([0,8,7,4,6,1,1,3,5,1,0,0,0,0,2,2,4,0,0] : List ℕ).getD s 0
  have table (s : Fin 19) (c : Fin 2) :
      0 < s.val →
      (10 ≤ s.val ∧ (s.val ≤ 13 ∨ s.val = 17 ∨ s.val = 18)) ∨
      score ((if s.val+c.val < 10 then s.val+c.val else 1)+s.val%10) < score s.val := by
    revert s c
    decide +kernel
  let pending (s : ℕ) :=
    ([0,12,11,9,8,10,8,3,7,3,9,8,5,7,2,2,4,6,2] : List ℕ).getD s 0
  have waitTable (s : Fin 19) (c : Fin 2) :
      0 < s.val →
      let next := (if s.val+c.val < 10 then s.val+c.val else 1)+s.val%10
      score next < pending s.val ∧
      (if s.val+c.val < 10 then pending next else score next) < pending s.val := by
    revert s c
    decide +kernel
  have small (s : Fin 19) : score s.val ≤ 12 ∧ pending s.val ≤ 12 := by
    revert s
    decide +kernel
  let ready (x : ℕ) : Prop := 11 ∣ x ∨ (Nat.digits 10 x).length%2 = 0
  classical
  let rank (x : ℕ) := if ready x then score (endSum x) else pending (endSum x)
  have decrease (x : ℕ) (hx : 0<x) : target (revAdd x) ∨ rank (revAdd x) < rank x := by
    let L := (Nat.digits 10 x).length
    let k := L-1
    let c := carry x k
    have hL : 0<L := List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr hx.ne')
    have hk : k+1=L := by dsimp [k]; omega
    have hc : c<2 := digit_carry_lt_two x (rev x) k
    obtain ⟨_,_,hrevLo,hrevHi⟩ := decimal_ends x hx
    have hlow : revAdd x%10 = endSum x%10 := by
      change (x+rev x)%10 = _
      rw [Nat.add_mod,hrevLo]
      simp only [endSum,Nat.add_comm]
    have high : revAdd x / 10^k = endSum x+c := by
      let v := 10^k
      have hv : 0<v := by dsimp [v]; positivity
      have h : x+rev x = (x%v+rev x%v) + v*(x/v+rev x/v) := by
        calc
          x+rev x = (x%v+v*(x/v))+(rev x%v+v*(rev x/v)) := by rw [Nat.mod_add_div,Nat.mod_add_div]
          _ = _ := by ring
      change (x+rev x)/v = _
      rw [h,Nat.add_mul_div_left _ _ hv]
      change c + (x/10^((Nat.digits 10 x).length-1) + rev x/10^((Nat.digits 10 x).length-1)) = _
      rw [hrevHi]
      exact Nat.add_comm _ _
    let M := (Nat.digits 10 (revAdd x)).length
    have hM₀ : L≤M := Nat.le_length_digits_le 10 x (revAdd x) (Nat.le_add_right _ _)
    have hM₁ : M≤L+1 := revAdd_length_le x
    obtain ⟨pos,lt10,_⟩ := decimal_ends (revAdd x) (hx.trans_le (Nat.le_add_right _ _))
    change 0<revAdd x/10^(M-1) at pos
    change revAdd x/10^(M-1)<10 at lt10
    have hpos : 0 < endSum x := Nat.add_pos_left (decimal_ends x hx).1 _
    have hsx := end_sum_lt x hx
    have tab : (10 ≤ endSum x ∧ (endSum x ≤ 13 ∨ endSum x = 17 ∨ endSum x = 18)) ∨
        score ((if endSum x+c < 10 then endSum x+c else 1)+endSum x%10) < score (endSum x) :=
      table ⟨_,hsx⟩ ⟨c,hc⟩ hpos
    have prep := waitTable ⟨endSum x, hsx⟩ ⟨c,hc⟩ hpos
    dsimp only at prep
    have same : M = L → endSum (revAdd x) = endSum x+c+endSum x%10 ∧ endSum x+c < 10 := by
      intro he
      have hh : revAdd x/10^(M-1) = endSum x+c := by rw [he]; exact high
      rw [hh] at lt10
      refine ⟨?_,lt10⟩
      change revAdd x/10^(M-1) + revAdd x%10 = _
      rw [hh,hlow]
    have dec : score (endSum (revAdd x)) < score (endSum x) ∨
        (M = L+1 ∧ 10 ≤ endSum x ∧ (endSum x ≤ 13 ∨ endSum x = 17 ∨ endSum x = 18)) := by
      by_cases he : M = L
      · obtain ⟨hs,lt⟩ := same he
        rw [if_pos lt, ← hs] at tab
        omega
      · have grow : M = L+1 := by omega
        have hh : M-1=k+1 := by omega
        have htop : revAdd x/10^(M-1) = (endSum x+c)/10 := by
          rw [hh,pow_succ,←Nat.div_div_eq_div_mul,high]
        rw [htop] at pos
        have big : ¬endSum x+c < 10 := by omega
        have hs : endSum (revAdd x) = 1+endSum x%10 := by
          change revAdd x/10^(M-1)+revAdd x%10 = _
          rw [htop,hlow]
          omega
        rw [if_neg big, ← hs] at tab
        exact tab.elim (fun h => Or.inr ⟨grow,h⟩) Or.inl
    by_cases div : ready x
    · have div' := multiple_step x div
      have nextReady : ready (revAdd x) := Or.inl div'
      rcases dec with less | ⟨_,gate⟩
      · right
        simp only [rank, if_pos div, if_pos nextReady]
        exact less
      · left
        obtain ⟨lower, upper⟩ := gate
        have unit : revAdd x % 10 = endSum x - 10 := by rw [hlow]; omega
        refine ⟨div', ?_, k, ?_, ?_⟩
        · rcases upper with h | h | h
          · exact Or.inl (by omega)
          · exact Or.inr (Or.inl (by omega))
          · exact Or.inr (Or.inr (by omega))
        · omega
        · omega
    · right
      have step : score (endSum (revAdd x)) < pending (endSum x) ∧
          (if M=L then pending (endSum (revAdd x)) else score (endSum (revAdd x))) <
            pending (endSum x) := by
        by_cases he : M = L
        · obtain ⟨hs,lt⟩ := same he
          simp only [if_pos lt, ← hs] at prep
          rw [if_pos he]
          exact prep
        · have hh : M-1=k+1 := by omega
          have htop : revAdd x/10^(M-1) = (endSum x+c)/10 := by
            rw [hh,pow_succ,←Nat.div_div_eq_div_mul,high]
          rw [htop] at pos
          have big : ¬endSum x+c < 10 := by omega
          have hs : endSum (revAdd x) = 1+endSum x%10 := by
            change revAdd x/10^(M-1)+revAdd x%10 = _
            rw [htop,hlow]
            omega
          simp only [if_neg big, ← hs] at prep
          rw [if_neg he]
          exact prep
      unfold rank
      rw [if_neg div]
      by_cases next : ready (revAdd x)
      · rw [if_pos next]
        exact step.1
      rw [if_neg next]
      have parity : L%2 ≠ 0 := fun h => div (Or.inr h)
      have parity' : M%2 ≠ 0 := fun h => next (Or.inr h)
      have he : M = L := by omega
      have branch := step.2
      rw [if_pos he] at branch
      exact branch
  have go (r x : ℕ) (hx : 0 < x) (bound : rank x ≤ r) :
      ∃ k ≤ r+1, target (revAdd^[k] x) := by
    induction r generalizing x with
    | zero =>
      rcases decrease x hx with hit | less
      · exact ⟨1,by omega,hit⟩
      · omega
    | succ r ih =>
      rcases decrease x hx with hit | less
      · exact ⟨1,by omega,hit⟩
      obtain ⟨k,hk,h⟩ := ih (revAdd x) (hx.trans_le (Nat.le_add_right _ _)) (by omega)
      exact ⟨k+1,by omega,by rw [Function.iterate_succ_apply]; exact h⟩
  apply go 12 n hn
  have initial := small ⟨endSum n,end_sum_lt n hn⟩
  dsimp only at initial
  unfold rank
  split_ifs <;> omega

def H1 : Prop :=
  ∃ T : ℕ, ∀ n : ℕ, 11 ∣ n → n%10 ≤ 3 →
    (∃ j : ℕ, n%10+10 ≤ n/10^j ∧ n/10^j ≤ n%10+11) →
    ∃ k ≤ T, ∀ d : Fin 9, d.val + 1 ∈ Nat.digits 10 (revAdd^[k] n)

def H2 : Prop :=
  ∃ T : ℕ, ∀ n : ℕ, 11 ∣ n → (n%10 = 7 ∨ n%10 = 8) →
    (∃ j : ℕ, n%10+10 ≤ n/10^j ∧ n/10^j ≤ n%10+11) →
    ∃ k ≤ T, ∀ d : Fin 9, d.val + 1 ∈ Nat.digits 10 (revAdd^[k] n)

theorem main : H1 → H2 → OMA.R_oeis_a249280_R1_H1_R1.H2 := by
  rintro ⟨a,lo⟩ ⟨b,hi⟩
  refine ⟨max a b + 13, ?_⟩
  intro t r _ hr _
  let x := 10^t*r+Nat.ofDigits 10 (Nat.digits 10 r).reverse
  obtain ⟨j,hj,hdiv,cls,shape⟩ := reach x (by unfold x; positivity)
  rcases cls with low | high
  · obtain ⟨k,hk,hit⟩ := lo _ hdiv low shape
    exact ⟨k+j,by omega,by rw [Function.iterate_add_apply]; exact hit⟩
  · obtain ⟨k,hk,hit⟩ := hi _ hdiv high shape
    exact ⟨k+j,by omega,by rw [Function.iterate_add_apply]; exact hit⟩

end OMA.R_oeis_a249280_R1_H1_R1_H2_R1
