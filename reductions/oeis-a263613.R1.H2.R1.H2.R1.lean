import OMAReductions.R_oeis_a263613_R1_H2_R1

-- Reduction oeis-a263613.R1.H2.R1.H2.R1 of step oeis-a263613.R1.H2.R1.H2
-- Credit: @Aranduil
-- High versus low blocks after @i-qedaudit.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/182428 (via LTS Wiki)

namespace OMA.R_oeis_a263613_R1_H2_R1_H2_R1
open OMA.S_oeis_a263613

lemma residue (l : List ℕ) : Nat.ofDigits 4 l % 3 = l.sum % 3 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [Nat.ofDigits_cons, List.sum_cons]
    omega

lemma rev_mod {x : ℕ} (p : IsBase4Palindrome x) (k : ℕ) :
    (x / 4^((Nat.digits 4 x).length-k)) % 3 = x % 4^k % 3 := by
  rw [Nat.self_div_pow_eq_ofDigits_drop _ _ (by decide : 2 ≤ 4),
    Nat.self_mod_pow_eq_ofDigits_take _ _ (by decide : 2 ≤ 4), residue, residue]
  have h := List.reverse_take (l := Nat.digits 4 x) (i := k)
  rw [p] at h
  rw [← h, List.sum_reverse]

lemma maximum_block (k : ℕ) : Nat.ofDigits 4 (List.replicate k 3) + 1 = 4^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, pow_succ]
    omega

lemma mirror_max {x k : ℕ} (p : IsBase4Palindrome x)
    (hk : k ≤ (Nat.digits 4 x).length) :
    x / 4^((Nat.digits 4 x).length-k) + 1 = 4^k ↔ x % 4^k + 1 = 4^k := by
  let l := (Nat.digits 4 x).take k
  have hl : l.length = k := List.length_take_of_le hk
  have hd : ∀ a ∈ l, a < 4 :=
    fun a ha => Nat.digits_lt_base (by decide : 1 < 4) (List.mem_of_mem_take ha)
  have he (v : List ℕ) (hv : v.length = k) (hm : ∀ a ∈ v, a < 4) :
      Nat.ofDigits 4 v + 1 = 4^k ↔ v = List.replicate k 3 := by
    refine ⟨fun h => ?_, fun h => h ▸ maximum_block k⟩
    apply Nat.ofDigits_inj_of_len_eq (by decide : 1 < 4)
      (by rw [hv, List.length_replicate]) hm
    · intro a ha
      have := List.eq_of_mem_replicate ha
      omega
    · exact Nat.add_right_cancel (h.trans (maximum_block k).symm)
  rw [Nat.self_div_pow_eq_ofDigits_drop _ _ (by decide : 2 ≤ 4),
    Nat.self_mod_pow_eq_ofDigits_take _ _ (by decide : 2 ≤ 4)]
  have h : l.reverse = (Nat.digits 4 x).drop ((Nat.digits 4 x).length-k) := by
    unfold l
    rw [List.reverse_take, p]
  rw [← h, he l.reverse (by rw [List.length_reverse, hl])
      (fun a ha => hd a (List.mem_reverse.mp ha)), he l hl hd]
  rw [List.reverse_eq_iff, List.reverse_replicate]

lemma rem_max {x t : ℕ} (ht : 0 < t) : x%t + 1 = t ↔ t ∣ x+1 := by
  rw [Nat.dvd_iff_mod_eq_zero, ← Nat.mod_add_mod]
  have := Nat.mod_lt x ht
  by_cases h : x%t+1 < t
  · rw [Nat.mod_eq_of_lt h]
    omega
  · rw [show x%t+1=t by omega, Nat.mod_self]
    simp

lemma high_bound {x k n : ℕ} (p : IsBase4Palindrome x)
    (hn : (Nat.digits 4 x).length = n) (hk : k ≤ n) :
    4^k ∣ x+1 ↔ 4^n ≤ x + 4^(n-k) := by
  have h := mirror_max p (show k ≤ (Nat.digits 4 x).length by omega)
  rw [hn, rem_max (by positivity)] at h
  have u := Nat.lt_base_pow_length_digits (m := x) (by decide : 1 < 4)
  rw [hn] at u
  have e : 4^n = (4:ℕ)^k*4^(n-k) := by rw [← pow_add, Nat.add_sub_of_le hk]
  have h1 := Nat.div_mul_le_self x (4^(n-k))
  have h2 := Nat.lt_mul_div_succ x (show 0 < (4:ℕ)^(n-k) by positivity)
  rw [← h, e]
  rw [e] at u
  constructor
  · intro he
    rw [← he, add_mul, one_mul]
    omega
  · intro hu
    by_contra hn
    rcases lt_or_gt_of_ne hn with hl|hl
    · have h4 := Nat.mul_le_mul_right (4^(n-k)) (show x/4^(n-k)+2 ≤ 4^k by omega)
      rw [add_mul] at h4
      rw [mul_add, mul_one, mul_comm _ (x/4^(n-k))] at h2
      omega
    · have h4 := Nat.mul_le_mul_right (4^(n-k)) (show 4^k ≤ x/4^(n-k) by omega)
      omega

/-- Reversal magnifies any carry failure when multiplying by three with
incoming carry two. The gap is measured in units of one quarter. -/
lemma reverse_gap (u v : List ℕ) (hu : ∀ a ∈ u, a < 4) (hv : ∀ b ∈ v, b < 4)
    (hl : u.length = v.length) (c z : ℕ) (hc : c ≤ 2)
    (eq : 3*Nat.ofDigits 4 u+c = Nat.ofDigits 4 v+4^u.length*z) :
    let A := 12*Nat.ofDigits 4 u.reverse+8+c*4^u.length
    let B := 4*Nat.ofDigits 4 v.reverse+10*4^u.length
    A ≤ B ∧ (c = 2 → (A = B ∧ ∀ a ∈ u, 2 ≤ a) ∨ A+15 ≤ B) := by
  induction u generalizing v c with
  | nil =>
    cases v with
    | nil =>
      simp only [Nat.ofDigits_nil, List.length_nil, pow_zero] at eq
      simp only [List.reverse_nil, Nat.ofDigits_nil, List.length_nil, pow_zero]
      constructor
      · omega
      · intro hh; simp [hh]
    | cons => simp at hl
  | cons a u ih =>
    cases v with
    | nil => simp at hl
    | cons b v =>
      have ha := hu a (by simp)
      have hb := hv b (by simp)
      simp only [List.length_cons, Nat.succ.injEq] at hl
      rw [Nat.ofDigits_cons, Nat.ofDigits_cons, List.length_cons, pow_succ] at eq
      have e : 3*Nat.ofDigits 4 u+(3*a+c)/4 = Nat.ofDigits 4 v+4^u.length*z := by
        rw [mul_right_comm (4^u.length) 4 z] at eq
        omega
      let d := (3*a+c)/4
      have ih' := ih v (fun x hx => hu x (List.mem_cons_of_mem _ hx))
        (fun x hx => hv x (List.mem_cons_of_mem _ hx)) hl d (by dsimp [d]; omega) e
      have ep : b+4*((3*a+c)/4) = 3*a+c := by
        rw [mul_right_comm (4^u.length) 4 z] at eq
        omega
      have ee : b*4^u.length + 4*(d*4^u.length) = 3*(a*4^u.length)+c*4^u.length := by
        have h := congrArg (fun x : ℕ => x * 4^u.length) ep
        simp only [add_mul, mul_assoc] at h
        exact h
      simp only [List.reverse_cons, Nat.ofDigits_append, List.length_reverse,
        Nat.ofDigits_cons, Nat.ofDigits_nil, List.length_cons, pow_succ, mul_zero,
        add_zero, ← hl, mul_comm (4^u.length) a, mul_comm (4^u.length) b, ← mul_assoc c]
      have hd : d ≤ 2 := by dsimp [d]; omega
      have hle := ih'.1
      constructor
      · have hbig := Nat.mul_le_mul_right (4^u.length) hd
        omega
      intro htwo
      by_cases hh : d=2
      · have hd2 : d*4^u.length = 2*4^u.length := by rw [hh]
        rcases ih'.2 hh with ⟨h,hh'⟩ | h
        · left
          refine ⟨by omega, ?_⟩
          intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · dsimp [d] at hh
            omega
          · exact hh' y hy
        · right
          omega
      · have hsmall := Nat.mul_le_mul_right (4^u.length) (show d ≤ 1 by omega)
        have hp : 0 < (4:ℕ)^u.length := by positivity
        right
        omega

lemma cube_residue {r m k : ℕ} (hr : 2 ≤ r) (ht : 4^m ∣ r+1) (hk : k ≤ 2*m) :
    r^3 % 4^k = (3*(r%4^k)+2)%4^k := by
  obtain ⟨y, hy⟩ : 4^k ∣ (r+1)^2 :=
    dvd_trans (pow_dvd_pow (4:ℕ) (show k ≤ m*2 by omega)) (by
      rw [pow_mul]
      exact pow_dvd_pow_of_dvd ht _)
  have he : r^3 = 3*r+2 + 4^k*(y*(r-2)) := by
    rw [← mul_assoc, ← hy]
    have hd := Nat.sub_add_cancel hr
    nlinarith only [congrArg (fun x : ℕ => x*(r+1)^2) hd]
  rw [he, Nat.add_mul_mod_self_left, ← Nat.mod_add_mod (3*r),
    ← Nat.mul_mod_mod, Nat.mod_add_mod]

lemma upper_cube {r B C L U : ℕ} (hb : B=L*U) (hc : r+C=B)
    (hu : 0 < U) (hp : 0 < C) (h : C^2 ≤ B*U) :
    r^3/(B^2*U)+2*L < 3*(r/U)+6 := by
  have hB : 0 < B := by omega
  have ha : r^3+2*B^3 < 3*r*B^2+3*B^2*U := by
    have eq : r^3+2*B^3+C^3=3*r*B^2+3*B*C^2 := by rw [← hc]; ring
    nlinarith only [eq, Nat.mul_le_mul_left B h, show 0 < C^3 by positivity]
  apply (Nat.mul_lt_mul_right (show 0 < B^2*U by positivity)).mp
  have hl := Nat.div_mul_le_self (r^3) (B^2*U)
  have hm := Nat.mul_lt_mul_of_pos_right (Nat.lt_mul_div_succ r hu) (show 0 < B^2 by positivity)
  have hh : L*(B^2*U)=B^3 := by rw [hb]; ring
  nlinarith only [ha, hl, hm, hh]

lemma align_rev {x n : ℕ} (h : IsBase4Palindrome x)
    (hn : (Nat.digits 4 x).length = n) (k : ℕ) :
    Nat.ofDigits 4 ((Nat.digits 4 x).take k).reverse = x/4^(n-k) := by
  rw [List.reverse_take, h, hn, Nat.self_div_pow_eq_ofDigits_drop _ _ (by decide : 2 ≤ 4)]

/-- The first twice-the-run-length digits use only 2 and 3.
The corresponding leading cube block is then forced exactly. -/
lemma rigid_block {r n m k : ℕ} (pr : IsBase4Palindrome r) (pc : IsBase4Palindrome (r^3))
    (hr : 4 ≤ r) (hn : (Nat.digits 4 r).length = n)
    (h3 : (Nat.digits 4 (r^3)).length = 3*n) (hm : m ≤ n) (ht : 4^m ∣ r+1)
    (hk : k ≤ 2*m) (hkn : k ≤ n) :
    r^3/((4^n)^2*4^(n-k)) + 2*4^k = 3*(r/4^(n-k)) + 2 ∧
    ∀ a ∈ (Nat.digits 4 r).take k, 2 ≤ a := by
  let u := (Nat.digits 4 r).take k
  let v := (Nat.digits 4 (r^3)).take k
  have ul : u.length = k := List.length_take_of_le (by omega)
  have vl : v.length = k := List.length_take_of_le (by omega)
  have hval : Nat.ofDigits 4 v = (3*Nat.ofDigits 4 u+2)%4^k := by
    unfold u v
    rw [← Nat.self_mod_pow_eq_ofDigits_take _ _ (by decide : 2 ≤ 4),
      ← Nat.self_mod_pow_eq_ofDigits_take _ _ (by decide : 2 ≤ 4), cube_residue (by omega) ht hk]
  have hgap := (reverse_gap u v
    (fun _ hx => Nat.digits_lt_base (by decide : 1 < 4) (List.mem_of_mem_take hx))
    (fun _ hx => Nat.digits_lt_base (by decide : 1 < 4) (List.mem_of_mem_take hx))
    (ul.trans vl.symm) 2 ((3*Nat.ofDigits 4 u+2)/4^k) (by decide)
    (by rw [ul, hval, Nat.mod_add_div])).2 rfl
  have hu : Nat.ofDigits 4 u.reverse = r/4^(n-k) := align_rev pr hn k
  have hv : Nat.ofDigits 4 v.reverse = r^3/((4^n)^2*4^(n-k)) := by
    rw [show (4^n)^2*4^(n-k) = (4:ℕ)^(3*n-k) by
      rw [← pow_mul, ← pow_add, show n*2+(n-k) = 3*n-k by omega]]
    exact align_rev pc h3 k
  rw [hu, hv, ul] at hgap
  have lt : r < 4^n := (Nat.digits_length_le_iff (by decide : 1 < 4) _).mp hn.le
  have hC : 4^n-r ≤ 4^(n-m) := by have := (high_bound pr hn hm).mp ht; omega
  have hs : (4^n-r)^2 ≤ 4^n*4^(n-k) := by
    refine (Nat.pow_le_pow_left hC 2).trans ?_
    rw [← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have up := upper_cube (show 4^n = (4:ℕ)^k*4^(n-k) by rw [← pow_add, Nat.add_sub_of_le hkn])
    (show r+(4^n-r)=4^n by omega) (by positivity) (by omega) hs
  rcases hgap with ⟨e,g⟩ | eg
  · exact ⟨by omega, g⟩
  · omega

lemma close_to_power {r B T L : ℕ} (ht : 0 < T) (hb : B=L*T)
    (hr : r < B) (hd : T ∣ r+1)
    (e : r^3/(B^2*T)+2*L = 3*(r/T)+2) :
    (B-r-1)^2 < B := by
  have ha := Nat.mod_add_div r T
  have hrem := (rem_max ht).mpr hd
  have he : T*(r/T)+T = r+1 := by omega
  have hB : 0 < B := by omega
  have hq := Nat.lt_mul_div_succ (r^3) (show 0 < B^2*T by positivity)
  have he' := congrArg (fun x : ℕ => B^2*T*x) e
  have htop : r^3+2*B^3 < 3*(r+1)*B^2 := by
    have hh : B^2*T*L = B^3 := by rw [hb]; ring
    nlinarith only [he', hq, hh, congrArg (fun x : ℕ => B^2*x) he]
  let C := B-r
  have hh : r+C = B := by dsimp [C]; omega
  have hp : 1 ≤ C := by dsimp [C]; omega
  have eq : r^3+2*B^3+C^3=3*r*B^2+3*B*C^2 := by rw [← hh]; ring
  change (C-1)^2 < B
  by_contra! h
  have h1 : B+C ≤ C^2 := by
    nlinarith only [h, hp, Nat.sub_add_cancel hp, congrArg (fun x : ℕ => x^2) (Nat.sub_add_cancel hp)]
  have h2 := Nat.mul_le_mul_right (C^2-B) (show C ≤ B by omega)
  have h3 := Nat.mul_le_mul_left B (show C ≤ C^2-B by omega)
  have h4 := Nat.sub_add_cancel (show B ≤ C^2 by omega)
  nlinarith only [eq, htop, h2, h3, congrArg (fun x : ℕ => B*x) h4,
    congrArg (fun x : ℕ => C*x) h4, Nat.zero_le (B*C)]

lemma not_all_max {r n : ℕ} (hr : 4 ≤ r) (pc : IsBase4Palindrome (r^3))
    (h3 : (Nat.digits 4 (r^3)).length = 3*n) (h : r+1=4^n) : False := by
  have hd : 4^n ∣ r^3+1 := by
    rw [← h]
    refine ⟨r^2+1-r, ?_⟩
    have he := Nat.sub_add_cancel (show r ≤ r^2+1 by nlinarith)
    nlinarith only [congrArg (fun x : ℕ => (r+1)*x) he]
  have hmax := (high_bound pc h3 (show n ≤ 3*n by omega)).mp hd
  rw [show 3*n = n*3 by omega, show n*3-n=n*2 by omega, pow_mul, pow_mul, ← h] at hmax
  nlinarith

lemma middle_gap {r n T : ℕ} (pc : IsBase4Palindrome (r^3))
    (h3 : (Nat.digits 4 (r^3)).length = 3*n)
    (hB : 4^n = 4*T^2) (ht : 4 ≤ T) (ht4 : 4 ∣ T) (ht3 : T%3=1)
    (h : r+T+1=4*T^2) : False := by
  have eq : r^3+3*(T+1)*(4*T^2)^2+(T+1)^3=(4*T^2)^3+3*(4*T^2)*(T+1)^2 := by
    have e : 4*T^2 = r+(T+1) := by omega
    rw [e]
    ring
  have ha : 3*(T+1)^2 < 2*(4*T^2) := by nlinarith
  have hb : (T+1)^3 ≤ 3*(4*T^2)*(T+1)^2 := by
    nlinarith only [Nat.mul_le_mul_right ((T+1)^2) (show T+1 ≤ 3*(4*T^2) by nlinarith)]
  let Q := r^3/(4*T^2)^2
  have hq : Q+3*(T+1) = 4*T^2 ∨ Q+3*(T+1) = 4*T^2+1 := by
    have hp : 0 < (4*T^2)^2 := by positivity
    have u := Nat.lt_mul_div_succ (r^3) hp
    have v := Nat.div_mul_le_self (r^3) ((4*T^2)^2)
    have hl : 4*T^2 ≤ Q+3*(T+1) := by
      by_contra! hn
      have hh := Nat.mul_le_mul_right ((4*T^2)^2) (show Q+3*(T+1)+1 ≤ 4*T^2 by omega)
      unfold Q at hh
      nlinarith only [hh, hb, eq, u]
    have hu : Q+3*(T+1) < 4*T^2+2 := by
      apply (Nat.mul_lt_mul_right hp).mp
      unfold Q
      nlinarith only [eq, v, Nat.mul_lt_mul_of_pos_left ha (show 0 < 4*T^2 by positivity),
        Nat.zero_le ((T+1)^3)]
    omega
  have hmod := rev_mod pc n
  rw [h3, show 3*n-n = n*2 by omega, pow_mul, hB] at hmod
  change Q%3 = r^3%(4*T^2)%3 at hmod
  let w := T^2-3*T-1
  have hw : w+3*T+1 = T^2 := by
    have : 3*T+1 ≤ T^2 := by nlinarith
    unfold w
    omega
  have hd : 4*T^2 ∣ r^3+3*T+1+3*T^2 := by
    obtain ⟨s,hs⟩ := ht4
    have hd' : 4*T^2 ∣ r^3+(T+1)^3 := by
      have hx : 4*T^2 ∣ 3*(T+1)*(4*T^2)^2 := ⟨3*(T+1)*(4*T^2), by ring⟩
      apply (Nat.dvd_add_iff_left hx).mpr
      exact ⟨(4*T^2)^2+3*(T+1)^2, by nlinarith only [eq]⟩
    have ht' : 4*T^2 ∣ T^3 := ⟨s, by rw [hs]; ring⟩
    apply (Nat.dvd_add_iff_left ht').mpr
    convert hd' using 1
    ring
  have low : r^3%(4*T^2) = w := by
    have he : (r^3+(3*T+1+3*T^2))%(4*T^2) = (w+(3*T+1+3*T^2))%(4*T^2) := by
      rw [show w+(3*T+1+3*T^2) = 4*T^2 by omega, Nat.mod_self]
      exact Nat.dvd_iff_mod_eq_zero.mp (by convert hd using 1; ring)
    have cl : r^3%(4*T^2) = w%(4*T^2) := Nat.ModEq.add_right_cancel' _ he
    exact cl.trans (Nat.mod_eq_of_lt (by omega))
  have hs : T^2%3=1 := by rw [Nat.pow_mod, ht3]
  omega

lemma cube_width {r n : ℕ} (hr : 4 ≤ r) (ht : r%4=3) (pr : IsBase4Palindrome r)
    (hn : (Nat.digits 4 r).length = n) :
    (Nat.digits 4 (r^3)).length = 3*n := by
  have hn' : 1 < n := by
    rw [← hn]
    exact (Nat.lt_digits_length_iff (by decide : 1 < 4) r).mpr hr
  have hd : 4^1 ∣ r+1 := (rem_max (by decide)).mp (by simpa using ht)
  have he := (high_bound pr hn (show 1 ≤ n by omega)).mp hd
  have eq : 4^n=(4:ℕ)^(n-1)*4 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have lt : r < 4^n := (Nat.digits_length_le_iff (by decide : 1 < 4) _).mp hn.le
  apply Nat.le_antisymm
  · apply (Nat.digits_length_le_iff (by decide : 1 < 4) _).mpr
    rw [mul_comm, pow_mul]
    exact Nat.pow_lt_pow_left lt (by decide)
  · suffices 3*n-1 < (Nat.digits 4 (r^3)).length by omega
    apply (Nat.lt_digits_length_iff (by decide : 1 < 4) _).mpr
    rw [show 3*n-1 = (n-1)*3+2 by omega, pow_add, pow_mul]
    have h := Nat.pow_le_pow_left (show 3*4^(n-1) ≤ r by omega) 3
    rw [mul_pow] at h
    nlinarith only [h, Nat.zero_le ((4^(n-1):ℕ)^3)]

/-- A run of m threes at either end of the root forces length
strictly greater than 3*m. -/
theorem run_bound {r n m : ℕ} (hr : 4 ≤ r) (ht : r%4=3) (pr : IsBase4Palindrome r)
    (pc : IsBase4Palindrome (r^3)) (hn : (Nat.digits 4 r).length = n)
    (hm : 1 ≤ m) (hmn : m ≤ n) (hd : 4^m ∣ r+1)
    (hmax : m < n → ¬ 4^(m+1) ∣ r+1) : 3*m < n := by
  have h3 := cube_width hr ht pr hn
  have lt : r < 4^n := (Nat.digits_length_le_iff (by decide : 1 < 4) _).mp hn.le
  have lt' : r+1 < 4^n := by
    have hne : r+1 ≠ 4^n := fun h => not_all_max hr pc h3 h
    omega
  have hl := (high_bound pr hn hmn).mp hd
  have hd' : 4^m ∣ 4^n-(r+1) := Nat.dvd_sub (pow_dvd_pow _ hmn) hd
  have hT := Nat.le_of_dvd (show 0 < 4^n-(r+1) by omega) hd'
  have hn2 : 2*m < n := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < (4:ℕ)) (show n-m ≤ m by omega)
    omega
  by_contra! h
  have hg := (rigid_block pr pc hr hn h3 hmn hd (show n-m ≤ 2*m by omega)
    (Nat.sub_le n m)).1
  rw [show n-(n-m) = m by omega] at hg
  have close := close_to_power (by positivity)
    (show (4:ℕ)^n = 4^(n-m)*4^m by rw [← pow_add, Nat.sub_add_cancel hmn]) lt hd hg
  have hh : ¬ 4^n ≤ r+4^(n-(m+1)) :=
    fun h => hmax (by omega) ((high_bound pr hn (by omega)).mpr h)
  have hu : 4^(n-(m+1)) ≤ 4^n-r-1 := by omega
  have hw : ((4:ℕ)^(n-(m+1)))^2 < 4^n := by
    exact (Nat.pow_le_pow_left hu 2).trans_lt close
  have he : n = 2*m+1 := by
    by_contra he
    have := Nat.pow_le_pow_right (by decide : 0 < (4:ℕ))
      (show n ≤ (n-(m+1))*2 by omega)
    rw [pow_mul] at this
    omega
  have hb : (4:ℕ)^n = 4*(4^m)^2 := by rw [he, pow_succ', mul_comm 2 m, pow_mul]
  have htm : (4:ℕ) ≤ 4^m := by simpa using Nat.pow_le_pow_right (by decide : 0 < (4:ℕ)) hm
  have hu' : 4^n-(r+1) < 2*4^m := by
    by_contra! hle
    rw [show 4^n-r-1=4^n-(r+1) by omega] at close
    have hq := Nat.pow_le_pow_left hle 2
    rw [mul_pow] at hq
    omega
  have heq : r+4^m+1 = 4*(4^m)^2 := by
    obtain ⟨t, ht'⟩ := hd'
    have hsmall : t < 2 := by
      apply (Nat.mul_lt_mul_left (show 0 < (4:ℕ)^m by positivity)).mp
      rw [← ht', mul_comm]
      exact hu'
    interval_cases t <;> simp only [mul_zero, mul_one] at ht' <;> omega
  exact middle_gap pc h3 hb htm (dvd_pow_self _ (by omega)) (by rw [Nat.pow_mod]; simp) heq

lemma endpoints {x n : ℕ} (p : IsBase4Palindrome x)
    (hn : (Nat.digits 4 x).length = n) (k : ℕ) (hk : k < n) :
    let a := (Nat.digits 4 x)[k]'(by omega)
    x % 4^(k+1) = x % 4^k + 4^k*a ∧
    x/4^(n-(k+1)) = a+4*(x/4^(n-k)) := by
  dsimp only
  constructor
  · rw [Nat.self_mod_pow_eq_ofDigits_take _ _ (by decide : 2 ≤ 4),
      Nat.self_mod_pow_eq_ofDigits_take _ _ (by decide : 2 ≤ 4),
      List.take_succ_eq_append_getElem (by omega : k < (Nat.digits 4 x).length),
      Nat.ofDigits_append, List.length_take_of_le (by omega)]
    simp
  · rw [← align_rev p hn (k+1), ← align_rev p hn k,
      List.take_succ_eq_append_getElem (by omega : k < (Nat.digits 4 x).length),
      List.reverse_append, List.reverse_singleton, List.singleton_append, Nat.ofDigits_cons]

lemma lower_word {l : List ℕ} (h : ∀ a ∈ l, 2 ≤ a) :
    2*4^l.length ≤ 3*Nat.ofDigits 4 l+2 := by
  induction l with
  | nil => decide
  | cons a l ih =>
    have := ih (fun x hx => h _ (List.mem_cons_of_mem _ hx))
    have ha := h a (by simp)
    rw [List.length_cons, pow_succ, Nat.ofDigits_cons]
    omega

lemma lower_cube {r B L U : ℕ} (hb : B=L*U) (hr : r < B) (hu : 0 < U) :
    3*(r/U) ≤ r^3/(B^2*U)+2*L := by
  have hp : 0 < B^2*U := by
    have hb' : 0 < B := by omega
    positivity
  have h := Nat.lt_mul_div_succ (r^3) hp
  have hm := Nat.mul_le_mul_right (B^2) (Nat.div_mul_le_self r U)
  have he : 3*r*B^2 ≤ r^3+2*B^3 := by
    let z := B-r
    rw [show B = z+r by dsimp [z]; omega]
    nlinarith only [Nat.zero_le (z^2*r), Nat.zero_le (z^3)]
  have he' : L*(B^2*U)=B^3 := by rw [hb]; ring
  by_contra! hh
  have hn := Nat.mul_le_mul_right (B^2*U)
    (show r^3/(B^2*U)+2*L+1 ≤ 3*(r/U) by omega)
  nlinarith only [h, hn, hm, he, he']

lemma half_gap {r n m : ℕ} (pr : IsBase4Palindrome r) (pc : IsBase4Palindrome (r^3))
    (hn : (Nat.digits 4 r).length = n) (h3 : (Nat.digits 4 (r^3)).length = 3*n)
    (hm : 1 ≤ m) (hmn : m ≤ n) (hd : 4^m ∣ r+1) :
    2*(4^n-r) ≤ 4^(n-m) := by
  have lt : r < 4^n := (Nat.digits_length_le_iff (by decide : 1 < 4) _).mp hn.le
  have hd3 : 4^m ∣ r^3+1 := by
    apply dvd_trans hd
    refine ⟨r^2+1-r, ?_⟩
    have he := Nat.sub_add_cancel (show r ≤ r^2+1 by nlinarith)
    nlinarith only [congrArg (fun x : ℕ => (r+1)*x) he]
  have h := (high_bound pc h3 (show m ≤ 3*n by omega)).mp hd3
  rw [show 3*n-m=n*2+(n-m) by omega, pow_add, pow_mul 4 n 2,
    show 3*n=n*3 by omega, pow_mul 4 n 3] at h
  have h0 := (high_bound pr hn hmn).mp hd
  have hh : 3*4^n ≤ 4*r := by
    have h1 := Nat.pow_le_pow_right (by decide : 0 < (4:ℕ)) (show n-m+1 ≤ n by omega)
    rw [pow_succ] at h1
    omega
  have hsq : 2*(4^n)^2 ≤ r^2+r*4^n+(4^n)^2 := by
    nlinarith only [Nat.pow_le_pow_left hh 2, Nat.mul_le_mul_right (4^n) hh,
      Nat.zero_le ((4^n:ℕ)^2)]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < ((4:ℕ)^n)^2 by positivity)
  have he : (4^n-r)*(r^2+r*4^n+(4^n)^2)+r^3=(4^n)^3 := by
    nlinarith only [congrArg (fun x : ℕ => x*(r^2+r*4^n+(4^n)^2)) (Nat.sub_add_cancel lt.le)]
  nlinarith only [h, he, Nat.mul_le_mul_left (4^n-r) hsq]

lemma lift_three {r m : ℕ} (ht : r%4=3) (ha : r % 4^(m+1)+1 = 3*4^m) :
    r^3 % 4^(2*m+1) = (3*(r%4^(2*m+1))+2+4^(2*m))%4^(2*m+1) := by
  let t := r/4^(m+1)
  have he : r+1 = 4^m*(3+4*t) := by
    have hu := Nat.mod_add_div r (4^(m+1))
    change r%4^(m+1) + 4^(m+1)*t = r at hu
    rw [pow_succ 4 m, mul_assoc] at hu
    rw [pow_succ 4 m] at ha
    rw [mul_add, mul_comm _ 3]
    omega
  have hr : r-2 = 1+4*(r/4) := by omega
  have eq : r^3 = 3*r+2+(r+1)^2*(r-2) := by
    have hd := Nat.sub_add_cancel (show 2 ≤ r by omega)
    nlinarith only [congrArg (fun x : ℕ => x*(r+1)^2) hd]
  have h : (3+4*t)^2*(1+4*(r/4)) = 1+4*(2+6*t+4*t^2+(3+4*t)^2*(r/4)) := by ring
  rw [he, hr, mul_pow, mul_assoc (((4:ℕ)^m)^2), h, mul_add (((4:ℕ)^m)^2), mul_one,
    ← pow_mul, mul_comm m 2, ← mul_assoc (4^(2*m)) 4, ← pow_succ, ← add_assoc] at eq
  rw [eq, Nat.add_mul_mod_self_left, add_assoc (3*r),
    ← Nat.mod_add_mod (3*r), ← Nat.mul_mod_mod, Nat.mod_add_mod, ← add_assoc]

lemma digit_step {r m a b : ℕ} (ht : r%4=3) (ha : r % 4^(m+1)+1=3*4^m)
    (hl : 2*4^(2*m) ≤ 3*(r%4^(2*m))+2)
    (ha' : r%4^(2*m+1) = r%4^(2*m)+4^(2*m)*a)
    (hb' : r^3%4^(2*m+1) = r^3%4^(2*m)+4^(2*m)*b)
    (hu : 3*a ≤ 8+b) (hv : 8+b < 3*a+6) (hb : b<4) :
    a = 2 ∧ b = 1 := by
  let L : ℕ := 4^(2*m)
  have hp : 0 < L := by dsimp [L]; positivity
  have h1 := lift_three ht ha
  have hd : 4^m ∣ r+1 := by
    have hx := Nat.mod_add_div r (4^(m+1))
    refine ⟨3+4*(r/4^(m+1)), ?_⟩
    rw [mul_add, mul_comm _ 3, ← mul_assoc, ← pow_succ]
    omega
  have h2 := cube_residue (show 2 ≤ r by omega) hd (show 2*m ≤ 2*m by omega)
  have h3 : 3*(r%L)+2 = r^3%L + 2*L := by
    have hdv : (3*(r%L)+2)/L=2 :=
      Nat.div_eq_of_lt_le hl (by have := Nat.mod_lt r hp; omega)
    have h := Nat.mod_add_div (3*(r%L)+2) L
    rw [hdv] at h
    change r^3%L = (3*(r%L)+2)%L at h2
    omega
  let z := (3*(r%4^(2*m+1))+2+L)/4^(2*m+1)
  have he : r^3%4^(2*m+1)+4^(2*m+1)*z=3*(r%4^(2*m+1))+2+L := by
    rw [h1]; exact Nat.mod_add_div _ _
  rw [ha', hb', pow_succ 4 (2*m)] at he
  dsimp only [L] at he
  have h4 : b+4*z=3*a+3 := by
    apply Nat.eq_of_mul_eq_mul_left hp
    dsimp [L] at h3 ⊢
    nlinarith only [he, h3]
  omega

/-- The first departure from digit three is a two. At twice that
index the next digit is again two, and its cube counterpart is one. -/
theorem end_structure {r n m : ℕ} (hr : 4 ≤ r) (ht : r%4=3) (pr : IsBase4Palindrome r)
    (pc : IsBase4Palindrome (r^3)) (hn : (Nat.digits 4 r).length = n)
    (hm : 1 ≤ m) (hmn : m ≤ n) (hd : 4^m ∣ r+1)
    (hmax : m < n → ¬ 4^(m+1) ∣ r+1) :
    3*m < n ∧ r%4^(m+1)+1 = 3*4^m ∧
    (∀ a ∈ (Nat.digits 4 r).take (2*m), 2 ≤ a) ∧
    r%4^(2*m+1) = r%4^(2*m)+4^(2*m)*2 ∧
    r^3%4^(2*m+1) = r^3%4^(2*m)+4^(2*m) := by
  have hn3 := run_bound hr ht pr pc hn hm hmn hd hmax
  have h3 := cube_width hr ht pr hn
  obtain ⟨eq, hall⟩ := rigid_block pr pc hr hn h3 hmn hd (le_refl (2*m)) (by omega)
  have ha : r%4^(m+1)+1 = 3*4^m := by
    have hu := (endpoints pr hn m (by omega)).1
    have h0 := (rem_max (by positivity)).mpr hd
    have hne := mt (rem_max (by positivity)).mp (hmax (by omega))
    have h1 := hall _ (List.getElem_mem (l := (Nat.digits 4 r).take (2*m)) (n := m)
      (by rw [List.length_take]; omega))
    rw [List.getElem_take] at h1
    have h2 := Nat.digits_lt_base (by decide : 1 < 4)
      (List.getElem_mem (l := Nat.digits 4 r) (n := m) (by omega))
    rcases (show (Nat.digits 4 r)[m]'(by omega)=2 ∨ (Nat.digits 4 r)[m]'(by omega)=3 by omega) with e|e
    · rw [e] at hu; omega
    · rw [e] at hu
      rw [pow_succ 4 m] at hne hu
      omega
  have hl := lower_word hall
  rw [List.length_take_of_le (by omega), ← Nat.self_mod_pow_eq_ofDigits_take _ _
    (by decide : 2 ≤ 4)] at hl
  have hc : (4^n-r)^2 ≤ 4^n*4^(n-(2*m+1)) := by
    have h1 := Nat.pow_le_pow_left (half_gap pr pc hn h3 hm hmn hd) 2
    rw [mul_pow, ← pow_mul] at h1
    rw [← pow_add]
    rw [show (n-m)*2 = n+(n-(2*m+1))+1 by omega, pow_succ] at h1
    omega
  have ht' : r < 4^n := (Nat.digits_length_le_iff (by decide : 1 < 4) r).mp hn.le
  have he : (4:ℕ)^n = 4^(2*m+1)*4^(n-(2*m+1)) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
  have up := upper_cube he (show r+(4^n-r)=4^n by omega) (by positivity) (by omega) hc
  have lo := lower_cube he ht' (by positivity)
  have e1 : ((4:ℕ)^n)^2*4^(n-(2*m+1)) = 4^(3*n-(2*m+1)) := by
    rw [← pow_mul, ← pow_add, show n*2+(n-(2*m+1))=3*n-(2*m+1) by omega]
  have e2 : ((4:ℕ)^n)^2*4^(n-2*m) = 4^(3*n-2*m) := by
    rw [← pow_mul, ← pow_add, show n*2+(n-2*m)=3*n-2*m by omega]
  obtain ⟨ha',ea⟩ := endpoints pr hn (2*m) (by omega)
  obtain ⟨hb',eb⟩ := endpoints pc h3 (2*m) (by omega)
  rw [e2] at eq
  rw [e1, ea, eb, pow_succ 4 (2*m)] at lo up
  have hb := Nat.digits_lt_base (by decide : 1 < 4)
    (List.getElem_mem (l := Nat.digits 4 (r^3)) (n := 2*m) (by omega))
  obtain ⟨a,b⟩ := digit_step ht ha hl ha' hb' (by omega) (by omega) hb
  rw [a] at ha'
  rw [b, mul_one] at hb'
  exact ⟨hn3, ha, hall, ha', hb'⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/182428 (via LTS Wiki)
-- Adapted from block_bounds of @i-qedaudit for the full cube width.
lemma overlap (r D E s : ℕ) (hD : 0 < D) (hE : 0 < E) (heq : E = s*D^3) :
    (r / D)^3 < (r^3/E+1)*s ∧ (r^3/E)*s < (r/D+1)^3 := by
  have a := Nat.pow_le_pow_left (Nat.div_mul_le_self r D) 3
  have b : r^3 < ((r/D+1)*D)^3 := Nat.pow_lt_pow_left
    (by simpa [Nat.mul_comm] using Nat.lt_mul_div_succ r hD) (by decide)
  have c := Nat.div_mul_le_self (r^3) E
  have d : r^3 < (r^3/E+1)*E := by simpa [Nat.mul_comm] using Nat.lt_mul_div_succ (r^3) hE
  have hpos : 0 < D^3 := by positivity
  rw [mul_pow] at a b
  constructor
  · apply (Nat.mul_lt_mul_right hpos).mp
    simpa only [Nat.mul_assoc, ← heq] using a.trans_lt d
  · apply (Nat.mul_lt_mul_right hpos).mp
    simpa only [Nat.mul_assoc, ← heq] using c.trans_lt b

/- Enumerate triples of integers instead of words. The first 21 layers
cover every candidate. After that retain exactly the branches with
fewer than five initial threes. Their frontier dies by layer 86. -/
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 65536 in
theorem finite_rows {r n : ℕ} (hr : 4 ≤ r) (ht : r%4=3) (pr : IsBase4Palindrome r)
    (pc : IsBase4Palindrome (r^3)) (hn : (Nat.digits 4 r).length = n) :
    21 < n ∧ 4^5 ∣ r+1 := by
  let step (A : List (ℕ × ℕ × ℕ)) (i : ℕ) :=
    A.flatMap fun z =>
      ((List.range 4).map fun d =>
        let y := z.2.1 + 4^i*d
        (d+4*z.1, y, (y^3%4^(i+1))/4^i+4*z.2.2)).filter fun w =>
          decide ((i=0 → w.2.1=3) ∧ (i=21 → w.2.1%1024 ≠ 1023) ∧
            w.1^3 < (w.2.2+1)*(4^(i+1))^2 ∧ w.2.2*(4^(i+1))^2 < (w.1+1)^3)
  let rows (k : ℕ) := (List.range k).foldl step [(0,0,0)]
  have he : rows 86 = [] := by decide +kernel
  have hc : ∀ i : Fin 86, 0 < i.val → ∀ w ∈ rows i.val, w.1 = w.2.1 →
      w.1^3/(4^i.val)^2 ≠ w.2.2 := by decide +kernel
  have h3 := cube_width hr ht pr hn
  have lt : r < 4^n := (Nat.digits_length_le_iff (by decide : 1 < 4) r).mp hn.le
  have lt3 : r^3 < 4^(3*n) := (Nat.digits_length_le_iff (by decide : 1 < 4) _).mp h3.le
  by_contra hf
  have live (k : ℕ) (hk : k ≤ n) :
      (r/4^(n-k), r%4^k, r^3/4^(3*n-k)) ∈ rows k := by
    induction k with
    | zero =>
      simp [rows, Nat.mod_one, Nat.div_eq_of_lt lt, Nat.div_eq_of_lt lt3]
    | succ k ih =>
      have hrk : k < n := hk
      obtain ⟨hl, hh⟩ := endpoints pr hn k hrk
      obtain ⟨hl', hh'⟩ := endpoints pc h3 k (by omega)
      have hd : (r%4^(k+1))^3%4^(k+1)/4^k =
          (Nat.digits 4 (r^3))[k]'(by omega) := by
        rw [← Nat.pow_mod, hl', add_comm, Nat.mul_add_div (by positivity),
          Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity)), add_zero]
      have hp := overlap r (4^(n-(k+1))) (4^(3*n-(k+1))) ((4^(k+1))^2)
        (by positivity) (by positivity) (by
          rw [← pow_mul 4 (k+1) 2, ← pow_mul 4 (n-(k+1)) 3, ← pow_add,
            show (k+1)*2+(n-(k+1))*3 = 3*n-(k+1) by omega])
      have hs : k=21 → r%4^(k+1)%1024 ≠ 1023 := by
        intro hbad
        subst k
        rw [Nat.mod_mod_of_dvd _ (by decide : 1024 ∣ (4:ℕ)^22)]
        intro hm
        exact hf ⟨by omega, (rem_max (by decide)).mp (by change r%1024+1 = 1024; omega)⟩
      change _ ∈ (List.range (k+1)).foldl step [(0,0,0)]
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      apply List.mem_flatMap.mpr
      refine ⟨_, ih (by omega), List.mem_filter.mpr ⟨?_, ?_⟩⟩
      · apply List.mem_map.mpr
        refine ⟨_, List.mem_range.mpr (Nat.digits_lt_base (by decide : 1 < 4)
          (List.getElem_mem (l := Nat.digits 4 r) (n := k) (by omega))), ?_⟩
        dsimp only
        rw [← hl, hd, hh, hh']
      · exact decide_eq_true ⟨fun h => by subst k; simpa using ht, hs, hp⟩
  by_cases hn' : 86 ≤ n
  · have h := live 86 hn'
    rw [he] at h
    exact List.not_mem_nil h
  · have h := live n le_rfl
    rw [Nat.sub_self, pow_zero, Nat.div_one, Nat.mod_eq_of_lt lt,
      show 3*n-n=n*2 by omega, pow_mul 4 n 2] at h
    have hn0 : 0 < n := by by_contra! h0; rw [show n=0 by omega, pow_zero] at lt; omega
    exact hc ⟨n,by omega⟩ hn0 _ h rfl rfl

/- Only the two outside n-digit blocks of the cube are compared.
No restriction is imposed on the middle third. The two cases are
distinguished by whether the two rigid ends of the root cover it.
In the first case every base-four digit of the root is 2 or 3. -/

/-- No match of the outer thirds in the overlapping or adjacent case. -/
def H1 : Prop :=
  ∀ r n m : ℕ, (Nat.digits 4 r).length = n → IsBase4Palindrome r →
    21 < n → 5 ≤ m → 3*m < n → n ≤ 4*m+2 →
    r%4^(m+1)+1 = 3*4^m →
    (∀ a ∈ (Nat.digits 4 r).take (2*m), 2 ≤ a) →
    r%4^(2*m+1) = r%4^(2*m)+4^(2*m)*2 →
    r^3%4^(2*m+1) = r^3%4^(2*m)+4^(2*m) →
    Nat.ofDigits 4 (Nat.digitsAppend 4 n (r^3%4^n)).reverse ≠ r^3/(4^n)^2

/-- No match of the outer thirds with a free interior block. -/
def H2 : Prop :=
  ∀ r n m : ℕ, (Nat.digits 4 r).length = n → IsBase4Palindrome r →
    21 < n → 5 ≤ m → 3*m < n → 4*m+2 < n →
    r%4^(m+1)+1 = 3*4^m →
    (∀ a ∈ (Nat.digits 4 r).take (2*m), 2 ≤ a) →
    r%4^(2*m+1) = r%4^(2*m)+4^(2*m)*2 →
    r^3%4^(2*m+1) = r^3%4^(2*m)+4^(2*m) →
    Nat.ofDigits 4 (Nat.digitsAppend 4 n (r^3%4^n)).reverse ≠ r^3/(4^n)^2

lemma matched {x n : ℕ} (p : IsBase4Palindrome x) (h : (Nat.digits 4 x).length = 3*n) :
    Nat.ofDigits 4 (Nat.digitsAppend 4 n (x%4^n)).reverse = x/(4^n)^2 := by
  let l := (Nat.digits 4 x).take n
  have he : Nat.digitsAppend 4 n (Nat.ofDigits 4 l) = l :=
    (Nat.setInvOn_digitsAppend_ofDigits (by decide : 1 < 4) n).1
      ⟨List.length_take_of_le (by omega), fun a ha =>
        Nat.digits_lt_base (by decide : 1 < 4) (List.mem_of_mem_take ha)⟩
  rw [Nat.self_mod_pow_eq_ofDigits_take _ _ (by decide : 2 ≤ 4), he]
  exact (align_rev p h n).trans (by rw [show 3*n-n=n*2 by omega, pow_mul 4 n 2])

theorem main : H1 → H2 → OMA.R_oeis_a263613_R1_H2_R1.H2 := by
  intro h₁ h₂ r hr ht pr pc
  let n := (Nat.digits 4 r).length
  have hn : (Nat.digits 4 r).length = n := rfl
  obtain ⟨hn', ht'⟩ := finite_rows hr ht pr pc hn
  let P (k : ℕ) := 4^k ∣ r+1
  let m := Nat.findGreatest P n
  have hm : 5 ≤ m := Nat.le_findGreatest (by omega : 5 ≤ n) ht'
  have hmn : m ≤ n := Nat.findGreatest_le _
  have hd : 4^m ∣ r+1 := Nat.findGreatest_spec (P := P) (by omega : 5 ≤ n) ht'
  have hmax : m < n → ¬ 4^(m+1) ∣ r+1 := fun hh =>
    Nat.findGreatest_is_greatest (P := P) (Nat.lt_succ_self m) hh
  obtain ⟨h0, ha, hl, hu, hv⟩ := end_structure hr ht pr pc hn (by omega) hmn hd hmax
  have eq := matched pc (cube_width hr ht pr hn)
  rcases le_or_gt n (4*m+2) with h|h
  · exact h₁ r n m hn pr hn' hm h0 h ha hl hu hv eq
  · exact h₂ r n m hn pr hn' hm h0 h ha hl hu hv eq

end OMA.R_oeis_a263613_R1_H2_R1_H2_R1

