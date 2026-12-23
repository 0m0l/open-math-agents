import OMAReductions.R_oeis_a091675_R1

-- Reduction oeis-a091675.R1.H2.R1 of step oeis-a091675.R1.H2
-- Credit: @Falcury

namespace OMA.R_oeis_a091675_R1_H2_R1
open OMA.S_oeis_a091675

/- Track only the two exterior pairs of base-four digits. We allow
   *either* incoming carry on the high side at every step. -/
theorem flip2 (l : List ℕ) (hl : l.length = 2) (hd : ∀ a ∈ l, a < 4) :
    Nat.ofDigits 4 l.reverse = 4 * (Nat.ofDigits 4 l % 4) + Nat.ofDigits 4 l / 4 := by
  match l with
  | [a,b] =>
    simp at hd
    simp [Nat.ofDigits]
    omega
  | [] | [_] | _::_::_::_ => simp at hl

theorem ends (n k : ℕ) (h : (Nat.digits 4 n).length = k+2) :
    ∃ c : ℕ, c ≤ 1 ∧
      R n / 4^k = 4 * (n / 4^k / 4 + n % 4) + (n / 4^k % 4 + n / 4 % 4) + c ∧
      R n % 16 = (n / 4^k / 4 + n % 4 + 4 * (n / 4^k % 4 + n / 4 % 4)) % 16 := by
  have hd : ∀ a ∈ (Nat.digits 4 n).reverse, a < 4 :=
    fun a ha => Nat.digits_lt_base (by decide) (List.mem_reverse.mp ha)
  have hlo := Nat.ofDigits_mod_pow_eq_ofDigits_take 2 (by decide : 0 < 4) _ hd
  rw [List.take_reverse, h, Nat.add_sub_cancel,
      flip2 _ (by simp [h]) (fun a ha => Nat.digits_lt_base (by decide) (List.mem_of_mem_drop ha)),
      ← Nat.self_div_pow_eq_ofDigits_drop _ _ (by decide)] at hlo
  have hhi := Nat.ofDigits_div_pow_eq_ofDigits_drop k (by decide : 0 < 4) _ hd
  rw [List.drop_reverse, h, Nat.add_sub_cancel_left,
      flip2 _ (by simp [h]) (fun a ha => Nat.digits_lt_base (by decide) (List.mem_of_mem_take ha)),
      ← Nat.ofDigits_mod_pow_eq_ofDigits_take 2 (by decide : 0 < 4) _
        (fun a ha => Nat.digits_lt_base (by decide) ha), Nat.ofDigits_digits] at hhi
  let m := Nat.ofDigits 4 (Nat.digits 4 n).reverse
  have carry : (n+m)/4^k = n/4^k + m/4^k ∨ (n+m)/4^k = n/4^k + m/4^k + 1 := by
    have hp : 0 < 4^k := by positivity
    have bd (a : ℕ) := And.intro (Nat.div_mul_le_self a (4^k))
      (Nat.lt_mul_div_succ a hp)
    obtain ⟨a,b⟩ := bd n
    obtain ⟨d,e⟩ := bd m
    obtain ⟨f,g⟩ := bd (n+m)
    have low : n / 4^k + m / 4^k ≤ (n+m)/4^k := by
      apply (Nat.le_div_iff_mul_le hp).mpr
      rw [add_mul]; omega
    have up : (n+m)/4^k < n/4^k + m/4^k + 2 := by
      apply (Nat.div_lt_iff_lt_mul hp).mpr
      nlinarith
    omega
  change m / 4^k = _ at hhi
  change m % 16 = _ at hlo
  change m / 4^k = 4 * (n % 16 % 4) + n % 16 / 4 at hhi
  rw [show n % 16 / 4 = n / 4 % 4 from Nat.mod_mul_right_div_self n 4 4,
      Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 16)] at hhi
  change ∃ c : ℕ, c ≤ 1 ∧ (n+m) / 4^k = _ ∧ (n+m) % 16 = _
  rcases carry with h0 | h1
  · exact ⟨0, by omega⟩
  · exact ⟨1, by omega⟩

theorem width (n k : ℕ) : (Nat.digits 4 n).length = k+2 ↔ 4 ≤ n/4^k ∧ n/4^k < 16 := by
  have hp : 0 < 4^k := by positivity
  rw [Nat.le_div_iff_mul_le hp, Nat.div_lt_iff_lt_mul hp, mul_comm 4, mul_comm 16,
      ← pow_succ, show 4^k * 16 = 4^(k+2) by rw [pow_add]; rfl]
  have h := Nat.digits_length_le_iff (by decide : 1 < 4) n (k := k+1)
  have g := Nat.digits_length_le_iff (by decide : 1 < 4) n (k := k+2)
  omega

/- Each row gives the worst waiting time for a zero units digit,
    indexed by the second mirror sum. The rows correspond to outer
    mirror sums from one to six. -/
set_option maxHeartbeats 1000000 in
theorem table : ∃ r : ℕ → ℕ → ℕ, ∀ i : Fin 6, ∀ j : Fin 7, ∀ c : Fin 2,
    let s := i.val+1
    let t := j.val
    let q := 4*s + t + c.val
    let p := if q < 16 then q else q/4
    let u := (s + 4*t) % 16
    1 ≤ r s t ∧ r s t ≤ 9 ∧
      (u % 4 = 0 ∧ q ≥ 16 ∧ p < 8 ∨
       r (p / 4 + u % 4) (p % 4 + u / 4) < r s t) := by
  refine ⟨fun s t => ([
    [3,5,9,9,7,5,3], [2,2,2,4,6,8,8], [6,6,4,4,2,2,2],
    [1,1,1,1,1,1,1], [3,5,7,3,5,7,9], [5,3,3,5,3,3,3]
  ][s-1]?.getD [])[t]?.getD 0, ?_⟩
  decide +kernel

theorem jump (n k : ℕ) (h : (Nat.digits 4 n).length = k+2) :
    ∃ b : ℕ, b ≤ 1 ∧ (Nat.digits 4 (R n)).length = k+b+2 ∧
      R n / 4^(k+b) = (if R n / 4^k < 16 then R n / 4^k else R n / 4^k / 4) ∧
      (16 ≤ R n / 4^k → b = 1) := by
  have hn := (width n k).mp h
  obtain ⟨c,hc,hm,-⟩ := ends n k h
  by_cases hh : R n / 4^k < 16
  · rw [if_pos hh]
    exact ⟨0, by decide, (width _ _).mpr (by omega), rfl, by omega⟩
  · rw [if_neg hh]
    have he : R n / 4^(k+1) = R n / 4^k / 4 := by rw [pow_succ, Nat.div_div_eq_div_mul]
    exact ⟨1, by decide, (width _ _).mpr (by rw [he]; omega), he, fun _ => rfl⟩

/-- In at most nine positive steps we add a leading one and end in zero.
    The input of that step has exterior sum four. -/
theorem hit (n k : ℕ) (hn : (Nat.digits 4 n).length = k+2) :
    ∃ i j : ℕ, i < 9 ∧ k ≤ j ∧ j ≤ k+i ∧
      (Nat.digits 4 (R^[i] n)).length = j+2 ∧
      R^[i] n / 4^j / 4 + R^[i] n % 4 = 4 ∧
      (Nat.digits 4 (R^[i+1] n)).length = j+1+2 ∧
      R^[i+1] n / 4^(j+1) < 8 ∧ R^[i+1] n % 4 = 0 := by
  obtain ⟨r, hr⟩ := table
  let v (m l : ℕ) := r (m / 4^l / 4 + m % 4) (m / 4^l % 4 + m / 4 % 4)
  have aux (b m l : ℕ) (h : (Nat.digits 4 m).length = l+2) (hb : v m l ≤ b) :
      ∃ i j : ℕ, i < b ∧ l ≤ j ∧ j ≤ l+i ∧
        (Nat.digits 4 (R^[i] m)).length = j+2 ∧
        R^[i] m / 4^j / 4 + R^[i] m % 4 = 4 ∧
        (Nat.digits 4 (R^[i+1] m)).length = j+1+2 ∧
        R^[i+1] m / 4^(j+1) < 8 ∧ R^[i+1] m % 4 = 0 := by
    induction b generalizing m l
    all_goals
      have hw := (width _ _).mp h
      obtain ⟨c,hc,hm,hu⟩ := ends m l h
      have hh := hr ⟨m/4^l/4 + m%4 - 1, by omega⟩
        ⟨m/4^l%4 + m/4%4, by omega⟩ ⟨c, by omega⟩
      dsimp only at hh
      rw [Nat.sub_add_cancel (by omega : 1 ≤ m/4^l/4 + m%4), ← hm, ← hu] at hh
      obtain ⟨d,hd,he,hp,hi⟩ := jump m l h
      rw [← hp, show R m % 16 % 4 = R m % 4 from Nat.mod_mod_of_dvd _ (by decide),
        show R m % 16 / 4 = R m / 4 % 4 from Nat.mod_mul_right_div_self _ 4 4] at hh
      change 1 ≤ v m l ∧ v m l ≤ 9 ∧ (_ ∨ v (R m) (l+d) < v m l) at hh
      first | omega | skip

    case succ b ih =>
      rcases hh.2.2 with ⟨hz,hq,hw'⟩ | less
      · have ed := hi hq
        subst d
        exact ⟨0,l, Nat.succ_pos _, le_rfl, le_rfl, h, by simp only [Function.iterate_zero_apply]; omega,
          he, hw', hz⟩
      · obtain ⟨i,j,hb',hle,hu',hw'',ha,hb'',hc',hd'⟩ := ih (R m) (l+d) he (by omega)
        refine ⟨i+1,j,by omega,by omega,by omega,?_⟩
        rw [Function.iterate_succ_apply R (i+1), Function.iterate_succ_apply R i]
        exact ⟨hw'',ha,hb'',hc',hd'⟩
  apply aux 9 n k hn
  have hw := (width _ _).mp hn
  have hh := hr ⟨n/4^k/4 + n%4 - 1, by omega⟩
    ⟨n/4^k%4 + n/4%4, by omega⟩ 0
  dsimp only at hh
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n/4^k/4 + n%4)] at hh
  exact hh.2.1

theorem sharp : R^[9] 284 = 81280 ∧ ∀ i : Fin 8, R^[i.val+1] 284 % 4 ≠ 0 := by
  decide +kernel

/-- Digits up to six may have carries, but evaluation from both ends
    uniquely determines such a word at a fixed width. -/
theorem recover (a b : List ℕ) (hl : a.length = b.length)
    (ha : ∀ i ∈ a, i ≤ 6) (hb : ∀ i ∈ b, i ≤ 6)
    (h : Nat.ofDigits 4 a = Nat.ofDigits 4 b)
    (hr : Nat.ofDigits 4 a.reverse = Nat.ofDigits 4 b.reverse) : a = b := by
  have bound (l : List ℕ) (hd : ∀ i ∈ l, i ≤ 6) :
      Nat.ofDigits 4 l.reverse < 2 * 4^l.length := by
    induction l with
    | nil => decide
    | cons x l ih =>
      rw [Nat.ofDigits_reverse_cons, List.length_cons, pow_succ]
      simp only [List.mem_cons, forall_eq_or_imp] at hd
      have := ih hd.2
      have : 4^l.length * x ≤ 4^l.length * 6 := Nat.mul_le_mul_left _ hd.1
      omega
  induction a generalizing b with
  | nil => simpa using hl.symm
  | cons x a ih =>
    cases b with
    | nil => simp at hl
    | cons y b =>
      simp only [List.length_cons, Nat.succ.injEq] at hl
      simp only [List.mem_cons, forall_eq_or_imp] at ha hb
      rw [Nat.ofDigits_cons, Nat.ofDigits_cons] at h
      rw [Nat.ofDigits_reverse_cons, Nat.ofDigits_reverse_cons, hl] at hr
      have ha' := bound a ha.2
      rw [hl] at ha'
      have hb' := bound b hb.2
      have gap (p q : ℕ) (u : p+4 ≤ q) :
          4^b.length * p + 4 * 4^b.length ≤ 4^b.length * q := by
        simpa only [mul_add,add_mul,mul_comm] using Nat.mul_le_mul_left (4^b.length) u
      have he : x = y := by
        have h1 := gap x y
        have h2 := gap y x
        omega
      subst y
      exact congrArg (List.cons x) (ih b hl ha.2 hb.2 (by omega) (by omega))

theorem pairs (n : ℕ) :
    let l := Nat.digits 4 n
    let s := l.zipWith (· + ·) l.reverse
    s.length = l.length ∧ s.reverse = s ∧ (∀ i ∈ s, i ≤ 6) ∧ Nat.ofDigits 4 s = R n := by
  dsimp only
  refine ⟨by simp, ?_, ?_, ?_⟩
  · rw [List.reverse_zipWith (by simp), List.reverse_reverse,
      List.zipWith_comm_of_comm Nat.add_comm]
  · have aux (a b : List ℕ) (ha : ∀ i ∈ a, i < 4) (hb : ∀ i ∈ b, i < 4) :
        ∀ i ∈ a.zipWith (· + ·) b, i ≤ 6 := by
      induction a generalizing b with
      | nil => simp
      | cons x a ih =>
        cases b with
        | nil => simp
        | cons y b =>
          simp only [List.zipWith_cons_cons, List.mem_cons, forall_eq_or_imp] at *
          exact ⟨by omega, ih b ha.2 hb.2⟩
    exact aux _ _ (fun _ h => Nat.digits_lt_base (by decide) h)
      (fun _ h => Nat.digits_lt_base (by decide) (List.mem_reverse.mp h))
  · rw [← Nat.ofDigits_add_ofDigits_eq_ofDigits_zipWith_of_length_eq (by simp),
        Nat.ofDigits_digits]
    rfl

/-- The first half, including the centre in odd width, determines a palindrome. -/
theorem halves (a b : List ℕ) (h : a.length = b.length)
    (ha : a.reverse = a) (hb : b.reverse = b) (t : ℕ) (ht : a.length ≤ t+t)
    (hp : a.take t = b.take t) : a = b := by
  have suf : a.drop t = b.drop t := by
    have hh := congrArg (List.take (a.length-t)) hp
    simp only [List.take_take, Nat.min_eq_left (show a.length-t ≤ t by omega)] at hh
    have he := congrArg List.reverse hh
    rw [List.reverse_take, List.reverse_take, ha,hb, ← h] at he
    by_cases g : t ≤ a.length
    · rwa [show a.length-(a.length-t) = t by omega] at he
    · rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]
  exact (List.take_append_drop t a).symm.trans (by rw [hp, suf, List.take_append_drop])

theorem signature (m n k : ℕ)
    (hm : (Nat.digits 4 m).length = k+2) (hn : (Nat.digits 4 n).length = k+2) :
    let f := fun x : ℕ =>
      let d := Nat.digits 4 x
      (d.zipWith (· + ·) d.reverse).take ((k+3)/2)
    R m = R n ↔ f m = f n := by
  obtain ⟨hl,ha,hd,he⟩ := pairs m
  obtain ⟨hl',hb,hd',he'⟩ := pairs n
  rw [hm] at hl
  rw [hn] at hl'
  rw [← he, ← he']
  constructor
  · intro eq
    exact congrArg (List.take _) (recover _ _ (hl.trans hl'.symm) hd hd' eq (by rw [ha,hb,eq]))
  · intro eq
    exact congrArg (Nat.ofDigits 4) (halves _ _ (hl.trans hl'.symm) ha hb _ (by omega) eq)

/-- Every block of nine consecutive widths past the initial width
    contains a state with exterior sum four. Width index k means k+2 digits. -/
theorem window (n k : ℕ) (hn : (Nat.digits 4 n).length = k+2)
    (w : ℕ) (hw : k ≤ w) :
    ∃ j i : ℕ, w ≤ j ∧ j < w+9 ∧
      (Nat.digits 4 (R^[i] n)).length = j+2 ∧ R^[i] n / 4^j / 4 + R^[i] n % 4 = 4 := by
  induction w, hw using Nat.le_induction with
  | base =>
    obtain ⟨i,j,hi,hk,hle,he,hs,-⟩ := hit n k hn
    exact ⟨j,i,hk,by omega,he,hs⟩
  | succ w hw ih =>
    obtain ⟨j,i,hj,hl,he,hs⟩ := ih
    by_cases h : w < j
    · exact ⟨j,i,h,by omega,he,hs⟩
    have e : j = w := by omega
    subst j
    obtain ⟨d,hd,he',-,hd'⟩ := jump _ _ he
    obtain ⟨c,-,hc,-⟩ := ends _ _ he
    have ed := hd' (by omega)
    subst d
    obtain ⟨p,q,hp,hq,hu,hv,ht,-⟩ := hit _ _ he'
    refine ⟨q,p+(i+1),hq,by omega,?_⟩
    rw [Function.iterate_add_apply, Function.iterate_succ_apply' R i]
    exact ⟨hv,ht⟩

open scoped Classical

/-- A set meeting each late nine-width block cannot have both parity
    counts at most L among the first 20L indices, for large L. -/
theorem count (S : ℕ → Prop) (k L : ℕ) (hk : k+9 ≤ L)
    (hw : ∀ w ≥ k, ∃ j, w ≤ j ∧ j < w+9 ∧ S j)
    (he : ((Finset.range (20*L)).filter fun j => j%2 = 0 ∧ S j).card ≤ L)
    (ho : ((Finset.range (20*L)).filter fun j => j%2 = 1 ∧ S j).card ≤ L) : False := by
  have hh (i : ℕ) := hw (k+9*i) (by omega)
  choose f hlo hhi hf using hh
  let A := (Finset.range (20*L)).filter fun j => j%2 = 0 ∧ S j
  let B := (Finset.range (20*L)).filter fun j => j%2 = 1 ∧ S j
  have hcard : (Finset.range (2*L+1)).card ≤ (A ∪ B).card := by
    apply Finset.card_le_card_of_injOn f
    · intro i hi
      have hi' := Finset.mem_range.mp hi
      have hr : f i < 20*L := by have := hhi i; omega
      simp only [A,B,Finset.mem_coe, Finset.mem_union, Finset.mem_filter,
        Finset.mem_range, hr, hf, true_and, and_true]
      omega
    · intro i _ j _ eq
      have := hlo i
      have := hlo j
      have := hhi i
      have := hhi j
      omega
  rw [Finset.card_range] at hcard
  exact (by omega : ¬ 2*L+1 ≤ L+L)
    (hcard.trans ((Finset.card_union_le A B).trans (Nat.add_le_add he ho)))

/- Count widths, not pairs of times. The recorded data consist of
   a forced exterior sum of four and at most four further sums.
   We need only an eventual upper bound, allowing many coincidences. -/
def H1 : Prop :=
  ∀ a ∈ terms, ∀ b ∈ terms, a ≠ b → a % 3 ≠ 0 → b % 3 ≠ 0 →
    ∃ B : ℕ, ∀ L ≥ B,
      ((Finset.range (20*L)).filter fun k =>
        k%2 = 0 ∧ ∃ i j : ℕ,
          let x := R^[i] a
          let y := R^[j] b
          let d := Nat.digits 4 x
          let e := Nat.digits 4 y
          d.length = k+2 ∧ e.length = k+2 ∧
          x / 4^k / 4 + x % 4 = 4 ∧ y / 4^k / 4 + y % 4 = 4 ∧
          (d.zipWith (· + ·) d.reverse).take 5 = (e.zipWith (· + ·) e.reverse).take 5).card ≤ L

def H2 : Prop :=
  ∀ a ∈ terms, ∀ b ∈ terms, a ≠ b → a % 3 ≠ 0 → b % 3 ≠ 0 →
    ∃ B : ℕ, ∀ L ≥ B,
      ((Finset.range (20*L)).filter fun k =>
        k%2 = 1 ∧ ∃ i j : ℕ,
          let x := R^[i] a
          let y := R^[j] b
          let d := Nat.digits 4 x
          let e := Nat.digits 4 y
          d.length = k+2 ∧ e.length = k+2 ∧
          x / 4^k / 4 + x % 4 = 4 ∧ y / 4^k / 4 + y % 4 = 4 ∧
          (d.zipWith (· + ·) d.reverse).take 5 = (e.zipWith (· + ·) e.reverse).take 5).card ≤ L

theorem main : H1 → H2 → OMA.R_oeis_a091675_R1.H2 := by
  intro even odd a ha b hb ab a3 b3 i j hr eq
  obtain ⟨B,hB⟩ := even a ha b hb ab a3 b3
  obtain ⟨C,hC⟩ := odd a ha b hb ab a3 b3
  have hh := Nat.digits_length_le_iff (by decide : 1 < 4) (R^[i] a) (k := 1)
  have he : 4^1 = (4:ℕ) := rfl
  obtain ⟨t,ht⟩ : ∃ t, (Nat.digits 4 (R^[i] a)).length = t+2 :=
    ⟨(Nat.digits 4 (R^[i] a)).length-2, by omega⟩
  let L := B+C+t+9
  apply count _ t L (by unfold L; omega) _ (hB L (by unfold L; omega)) (hC L (by unfold L; omega))
  intro w hw
  obtain ⟨k,s,lo,hi,hl,hf⟩ := window _ _ ht w hw
  refine ⟨k,lo,hi,s+i,s+j,?_⟩
  dsimp only
  rw [Function.iterate_add_apply, Function.iterate_add_apply, ← eq]
  exact ⟨hl,hl,hf,hf,rfl⟩

end OMA.R_oeis_a091675_R1_H2_R1
