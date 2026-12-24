import OMAReductions.R_oeis_a335898_R1

/-!
# Binary lifts of adjacent rises in the Booker–Alkan recursion

Call an index q a rise at r if a(q)=r and a(q+1)=r+1. For d=2r or 2r+1 put
x=d(q+1). If a(x−1)=a(x)=d, the two quotient indices are exactly q, q+1.
Consequently a(x+1)=2r+1. For d even we have a rise at 2r. For d odd the
next quotient is still q+1, so a(x+2)=2r+2 and we have a rise at 2r+1.

The two remaining questions ask for the existence of a suitable rise among
the rises at a given level. These are sufficient tests. We make no claim
of necessity. They have finite search spaces at each level. Start at r=11
because the odd test can fail lower down, for instance at r=10. The kernel
checks the base cases by validating a table of 8195 terms including index
zero. Each term occupies five bits, least significant first. No trust in the
table is needed. See validate and small_rises.

The unconditional bounds localize the search. Write T = 2^(k(k+1)/2).
For k ≥ 2 all terms through 3T are at most 2^k and all terms from 2T
onward are at least 2^k. Moreover the last term of the long constant
interval in bands is followed by a rise of exactly one. This handles the
even lift of powers of two outright. The two tests imply every positive
level admits a rise, which in particular settles the requested modular
coverage conditional on the tests.

The sequence definition is due to the OEIS A335898 statement contributor
@eltociear. The recurrence lemma is from the parent reduction by
@jh005479-sudo.
-/

namespace OMA.R_oeis_a335898_R1_H1_R1
open OMA.S_oeis_a335898 BookerAlkan

/-- For a rise strictly between consecutive powers of two, does some such rise
also have an equal pair at the boundary obtained by scaling by 2r? -/
def H1 : Prop :=
  ∀ k r : ℕ, 2 ≤ k → 11 ≤ r → 2^k < r → r < 2^(k+1) →
    (∃ i, 3 * 2^(k*(k+1)/2) < i ∧ i < 2 * 2^((k+1)*(k+2)/2) ∧
      a i = r ∧ a (i+1) = r+1) →
    ∃ q : ℕ, a q = r ∧ a (q+1) = r+1 ∧
      a (2*r*(q+1)-1) = 2*r ∧ a (2*r*(q+1)) = 2*r

/-- The odd scaling test includes the case when the rise leaves a power of two. -/
def H2 : Prop :=
  ∀ k r : ℕ, 2 ≤ k → 11 ≤ r → 2^k ≤ r → r < 2^(k+1) →
    (∃ i, 3 * 2^(k*(k+1)/2) ≤ i ∧ i < 2 * 2^((k+1)*(k+2)/2) ∧
      a i = r ∧ a (i+1) = r+1) →
    ∃ q : ℕ, a q = r ∧ a (q+1) = r+1 ∧
      a ((2*r+1)*(q+1)-1) = 2*r+1 ∧ a ((2*r+1)*(q+1)) = 2*r+1

theorem extend {v L R P : ℕ} (hv : 4 ≤ v) (hP : 1 ≤ P) (hPL : P ≤ L)
    (hR : 2*L ≤ R) (hRL : R ≤ 2*v*L) (hc : 2*v*P < R)
    (past : ∀ n, P ≤ n → n ≤ R → v ≤ 2*a n ∧ a n ≤ v)
    (flat : ∀ n, L ≤ n → n ≤ R → a n = v) :
    ∀ m, L ≤ m → m ≤ 2*v*(R+1) →
      v ≤ a m ∧ a m ≤ 2*v ∧ (2*v*L+2 ≤ m → a m = 2*v) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro lm mr
    by_cases h : m ≤ R
    · rw [flat m lm h]
      refine ⟨le_rfl, by omega, ?_⟩
      intro g
      omega
    have child (j : ℕ) (hj : m ≤ j+2) (jm : j < m) :
        v ≤ 2*a (j / a j) ∧ a (j / a j) ≤ v ∧
          (2*v*L+2 ≤ m → a (j / a j) = v) := by
      obtain ⟨lo,hi,eqn⟩ := ih j jm (by omega) (by omega)
      have hp : 0 < a j := by omega
      have jl : P ≤ j / a j := by
        apply (Nat.le_div_iff_mul_le hp).mpr
        calc
          P * a j ≤ P * (2*v) := Nat.mul_le_mul_left _ hi
          _ ≤ j := by rw [Nat.mul_comm]; omega
      have jr : j / a j ≤ R := by
        apply Nat.lt_succ_iff.mp
        apply (Nat.div_lt_iff_lt_mul hp).mpr
        by_cases h' : 2*v*L+2 ≤ j
        · rw [eqn h', Nat.mul_comm]
          exact lt_of_lt_of_le jm mr
        · calc
            j < (2*L+1)*v := by rw [add_mul, one_mul, show 2*L*v = 2*v*L by ring]; omega
            _ ≤ (R+1)*a j := Nat.mul_le_mul (by omega) lo
      refine ⟨(past _ jl jr).1, (past _ jl jr).2, fun hm => flat _ ?_ jr⟩
      apply (Nat.le_div_iff_mul_le hp).mpr
      calc
        L * a j ≤ L * (2*v) := Nat.mul_le_mul_left _ hi
        _ ≤ j := by rw [Nat.mul_comm]; omega
    obtain ⟨k, hk⟩ : ∃ k, m = k+3 := ⟨m-3, by omega⟩
    obtain ⟨l₁,u₁,e₁⟩ := child (k+2) (by omega) (by omega)
    obtain ⟨l₂,u₂,e₂⟩ := child (k+1) (by omega) (by omega)
    rw [hk, recurrence]
    exact ⟨by omega, by omega, fun hm => by rw [e₁ (by omega), e₂ (by omega)]; omega⟩

theorem bands (k : ℕ) (hk : 2 ≤ k) :
    let v := 2^k
    ∃ P L R : ℕ, 1 ≤ P ∧ P ≤ L ∧ 2*L ≤ R ∧ R ≤ 2*v*L ∧ 2*v*P < R ∧
      (∀ n, P ≤ n → n ≤ R → v ≤ 2*a n ∧ a n ≤ v) ∧
      (∀ n, L ≤ n → n ≤ R → a n = v) ∧ a (R+1) = v+1 ∧
      2^(k*(k+1)/2) ≤ L ∧ L < 2 * 2^(k*(k+1)/2) ∧
      3 * 2^(k*(k+1)/2) ≤ R ∧ R+1 < 4 * 2^(k*(k+1)/2) ∧
      (∀ n, n ≤ R → a n ≤ v) ∧
      (∀ j, 2 ≤ j → j ≤ k → ∀ n, 2 * 2^(j*(j+1)/2) ≤ n → n ≤ R → 2^j ≤ a n) := by
  induction k, hk using Nat.le_induction with
  | base =>
    refine ⟨3,14,28,by decide,by decide,by decide,by decide,by decide,?_,?_,by decide +kernel,by decide,by decide,by decide,by decide,?_,?_⟩
    · intro n h1 h2
      interval_cases n <;> decide +kernel
    · intro n h1 h2
      interval_cases n <;> decide +kernel
    · intro n h
      interval_cases n <;> decide +kernel
    · intro j hj hj' n hn hn'
      obtain rfl : j = 2 := by omega
      norm_num at hn
      interval_cases n <;> decide +kernel
  | succ k hk ih =>
    let v := 2^k
    have hv : 4 ≤ v := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk
    obtain ⟨P,L,R,hp,hl,hr,hb,hc,past,flat,jump,tl,lt2,tr,rt4,upper,lower⟩ := ih
    have ext := extend (v := v) hv hp hl hr hb hc past flat
    have ev : 2^(k+1) = 2*v := by rw [pow_succ, Nat.mul_comm]
    let t : ℕ := 2^(k*(k+1)/2)
    have te : 2^((k+1)*(k+1+1)/2) = 2*v*t := by
      rw [show (k+1)*(k+1+1)/2 = k*(k+1)/2+(k+1) by
        rw [show (k+1)*(k+1+1) = k*(k+1)+2*(k+1) by ring, Nat.add_mul_div_left _ _ (by decide)],
        pow_add, ev, Nat.mul_comm]
    change t ≤ L at tl
    change L < 2*t at lt2
    change 3*t ≤ R at tr
    change R+1 < 4*t at rt4
    change ∀ n, n ≤ R → a n ≤ v at upper
    simp only [ev,te]
    have hL : L ≤ 2*v*L+2 := by nlinarith
    have hR : 2*(2*v*L+2) ≤ 2*v*(R+1) := by nlinarith [Nat.mul_le_mul_left v hr]
    refine ⟨L, 2*v*L+2, 2*v*(R+1), by omega, hL, hR, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change R ≤ 2*v*L at hb
      nlinarith [Nat.mul_le_mul_left (2*v) (show R+1 ≤ 2*(2*v*L+2) by omega)]
    · nlinarith [Nat.mul_le_mul_left v hr]
    · intro n hn hn'
      obtain ⟨loo,hii,_⟩ := ext n hn hn'
      omega
    · intro n hn hn'
      exact (ext n (by omega) hn').2.2 hn
    · let u := 2*v*(R+1)
      have hbig : 2*v*L+2 ≤ u-1 := by unfold u; omega
      have eu : a u = 2*v := (ext u (by omega) le_rfl).2.2 (by omega)
      have eu' : a (u-1) = 2*v := (ext _ (by omega) (Nat.sub_le u 1)).2.2 hbig
      have first : u / a u = R+1 := by
        rw [eu]
        exact Nat.mul_div_cancel_left _ (by omega)
      have second : (u-1) / a (u-1) = R := by
        rw [eu']
        have hmul : u = R*(2*v) + 2*v := by unfold u; ring
        exact le_antisymm
          (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr
            (by rw [Nat.succ_mul]; omega)))
          ((Nat.le_div_iff_mul_le (by omega)).mpr (by omega))
      have recu : a (u+1) = a (u / a u) + a ((u-1) / a (u-1)) := by
        simpa only [show u-2+3 = u+1 by omega, show u-2+2 = u by omega,
          show u-2+1 = u-1 by omega] using recurrence (u-2)
      change a (u+1) = 2*v+1
      rw [recu, first, second, jump, flat R (by omega) le_rfl]
      unfold v
      omega
    · exact (Nat.mul_le_mul_left (2*v) tl).trans (by omega)
    · nlinarith [Nat.mul_le_mul_left (2*v) (show L+1 ≤ 2*t by omega)]
    · nlinarith [Nat.mul_le_mul_left (2*v) tr]
    · nlinarith [Nat.mul_le_mul_left (2*v) (show R+2 ≤ 4*t by omega)]
    · intro n hn
      by_cases h : n ≤ R
      · have := upper n h
        omega
      · exact (ext n (by omega) hn).2.1
    · intro j hj hj' n hn hn'
      by_cases h : j ≤ k
      · by_cases h' : n ≤ R
        · exact lower j hj h n hn h'
        · exact (Nat.pow_le_pow_right (by decide : 1 ≤ 2) h).trans (ext n (by omega) hn').1
      · obtain rfl : j = k+1 := by omega
        rw [te] at hn
        have hh : 2*v*L+2 ≤ 2*(2*v*t) := by
          nlinarith [Nat.mul_le_mul_left (2*v) (show L+1 ≤ 2*t by omega)]
        rw [ev, (ext n (by omega) hn').2.2 (by omega)]


theorem envelope (k : ℕ) (hk : 2 ≤ k) :
    (∀ n, n ≤ 3 * 2^(k*(k+1)/2) → a n ≤ 2^k) ∧
    (∀ n, 2 * 2^(k*(k+1)/2) ≤ n → 2^k ≤ a n) := by
  constructor
  · obtain ⟨P,L,R,_,_,_,_,_,_,_,_,_,_,hR,_,upper,_⟩ := bands k hk
    intro n hn
    exact upper n (hn.trans hR)
  · intro n hn
    obtain ⟨P,L,R,_,_,_,_,_,_,_,_,_,_,hR,_,_,lower⟩ :=
      bands (k+n) (by omega)
    have h : n ≤ (k+n)*(k+n+1)/2 := by
      have := Nat.mul_le_mul (show n ≤ k+n by omega) (show 2 ≤ k+n+1 by omega)
      omega
    have hz := Nat.lt_two_pow_self (n := (k+n)*(k+n+1)/2)
    exact lower k hk (by omega) n hn (by omega)

theorem full_window (k : ℕ) (hk : 2 ≤ k) (n : ℕ)
    (h₁ : 2 * 2^(k*(k+1)/2) ≤ n) (h₂ : n ≤ 3 * 2^(k*(k+1)/2)) :
    a n = 2^k := le_antisymm ((envelope k hk).1 n h₂) ((envelope k hk).2 n h₁)

theorem transition {k n : ℕ} (hk : 2 ≤ k) (h₁ : 2^k < a n) (h₂ : a n < 2^(k+1)) :
    3 * 2^(k*(k+1)/2) < n ∧ n < 2 * 2^((k+1)*(k+2)/2) :=
  ⟨lt_of_not_ge (fun hn => h₁.not_ge ((envelope k hk).1 _ hn)),
   lt_of_not_ge (fun hn => h₂.not_ge ((envelope (k+1) (by omega)).2 _ hn))⟩

theorem spread (f : ℕ → Bool) (s i : ℕ)
    (h : (Nat.rec (motive := fun _ => ℕ → Bool) f
          (fun j g x => g x && g (x+2^j)) s i) = true) :
    ∀ n, i ≤ n → n < i+2^s → f n = true := by
  induction s generalizing i with
  | zero =>
    intro n hn hn'
    have : n = i := by simp only [pow_zero] at hn'; omega
    subst n
    exact h
  | succ j ih =>
    rw [Bool.and_eq_true] at h
    intro n hl hu
    rw [pow_succ] at hu
    by_cases e : n < i+2^j
    · exact ih i h.1 n hl e
    · exact ih (i+2^j) h.2 n (by omega) (by omega)

theorem validate (b : ℕ → ℕ) (s : ℕ) (h₀ : b 0 = 0) (h₁ : b 1 = 1) (h₂ : b 2 = 1)
    (h : (Nat.rec (motive := fun _ => ℕ → Bool)
      (fun i => b (i+3) == b ((i+2) / b (i+2)) + b ((i+1) / b (i+1)))
      (fun j g x => g x && g (x+2^j)) s 0) = true) :
    ∀ n, n < 2^s+3 → a n = b n := by
  have ok := spread (fun i => b (i+3) == b ((i+2) / b (i+2)) + b ((i+1) / b (i+1))) s 0 h
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases u : n < 3
    · interval_cases n
      · rw [h₀]; rfl
      · rw [h₁]; rfl
      · rw [h₂]; rfl
    obtain ⟨i,rfl⟩ : ∃ i, n=i+3 := ⟨n-3,by omega⟩
    have e := eq_of_beq (ok i (by omega) (by omega))
    have p := Nat.div_le_self (i+2) (b (i+2))
    have q := Nat.div_le_self (i+1) (b (i+1))
    rw [recurrence,ih (i+2) (by omega) (by omega),ih (i+1) (by omega) (by omega),
        ih ((i+2)/b (i+2)) (by omega) (by omega),ih ((i+1)/b (i+1)) (by omega) (by omega)]
    exact e.symm

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
theorem small_rises (r : ℕ) (hr : 1 ≤ r) (hr' : r ≤ 21) :
    ∃ i : ℕ, 0 < i ∧ a i = r ∧ a (i+1) = r+1 := by
  let b := fun j : ℕ => (0x5294a5294a5294a52b5a56b4ad695ad2b5a56b4ad695bda95bda95bda95bda95bda95ad2b5a56b4ad695ad2b5a56b4adad6b5ad6b5ad6b5ad6b5ad7b52b5b5697b52b5b5697b52b5a56b4ad695ad2b5a56b4ad695ad2b5a56b4ad695ad2b5a56b4aded4aded4aded4ad6d5a5ed4ad695ad2b5a56b4ad695ad2b5a56b4ad695ad2b5a56b4ad695bda95bda95bda95bda95bda95ad2b5a56b4ad695ad2b5a56b4a5294a5294a5294a5294a52b5a56b4ad695ad2b5a56b4ad695ad2b5a56b4ad695ad2b5a56b4a5294a5294a5294a5294a52b5a56b4ad695ad2b5a56b4ad695ad2b5a56b4ad695ad2b5a56b4a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a52b5a56b4ad6b6ad6d5adab5b56b6ad6d5adab5b56b6ad6d5adab4a5294a5294a5294a5294a52939d6d4a56939d6d4a56939d6d4a56939d6d4a5695ad2b5a56b4a5294a5294a5294a5294a5274ad273ada94ad273ada94ad273ada94ad273ada94ad2b5a56b4a5294a5294a5294a5294a4e75b5295a4e75b5295a4e75b5295a4e75b5295a4e75b5295a56b4a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294ad695ad2b5a56b4ad695ad2b5a56b4ad695ad2b5a56b4ada94a4e95ace54a4e939d273a4e749ce939d272a5274ad672a5274a5294a5294a5294a5294ad672a5274ad673a4e749ce939d273a4e74ad672a5274ad672a5274a5294a5294a5294a5294a5693a56b39d273a4e749ce939d273a4e74ad672a5274ad672a5274a5294a5294a5294a5294a5693a4e749ce939d273a4e749ce939d273a4e749ce939d273a4e74a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a52939d273a4e749ce939d273a4e74a5294a5294a5294a5294a5294a5294a5294a5294a5294a529295252a4a54ace54ace54ace54a5294a5294a5294a5294a5294a5294a5294a5294a52949ce53a46549ce53a46549ce53a4654a5294a5294a5294a5294a5294a5294a5294a5294a5294a52b48ca939ca748ca939ca5494a939d273a4e749ce939d273a4e74a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a52949ce939d273a4e749ce939d273a4e749ce939d273a4e749ce939d273a4e749ce939d273a4a129425284a5094a129425295273a4e749ce939d273a4e749ce939d273a4e749ce9284a5094a129425284a5095252a4a5494a939d273a4e749ce939d273a4e749ce939d273a4e749ce939d27184a938ca938ca938ca938ca939d273a4e749ce939d273a4e74a5294a5294a5294a5294a5273a4e749ce939d273a4e749ce939d273a4e749ce939d273a4e74a5294a52949ca7394e729ce539ca7394e729ce539ca7394e729ce539ca7394e729ce539ca74a5294a5294a5294a5294a52928ce928ce729ce539ca7394e729ce539ca7394e729ce539ca74a5294a5294a5294a5294a52949467394e729ce539ca7394e729ce539ca7394e729ce539ca74a5294a5294a5294a5294a4a339ca7394e729ce539ca7394e73a4e749ce939d273a4e749ca7394e729ce539ca7394e729ce539ca7394e729ce539ca739d273a4e749ce939d273a4e7394e7294a5294a5294a5294a5294a5294a5294a5294a738ca938ca939d273a4e749ce938ca5094a129425284a5094a3294a5294a5294a5294a529ce32a4e32a4e32a4e32a4e329425284a5084210842528ca5294a5294a5294a5294a738ca938ca938ca938ca938ca5084210842108421094a3294a5294a5294a5294a738ca9295252a4a5494a929527294a5294a5294a5294a5294a5294a5294a5294a5294a529ce539ca7394e729ce539ca5294a5294a5294a5294a5294a5294a5294a5294a5294a7394e729ce539ca7394e7294a5294a5294a5294a5294a5294a5294a5294a5294a329ca319d2529ca319d2529ca5294a5294a5294a5294a5294a5294a5294a5294a528ca728c67494a728c67494a7294a5294a5294a5294a5294a5294a5294a5294a528c67294e539ca7394e729ce539ca5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a529ce32942528ca31946328c6518ca5294a5294a5294a5294a5294a5294a5294a5294a529ca328c6518ca31946328c6518ca31946328c6518ca3084210842108421084212946518ca31946328c6518ca31946328c6518ca30842108421084210842129c612946518ca31946328c6518ca319463294a5294a5294a5294a5294a5294a5294a5294a5294a528c6518ca31946328c6518ca5294a5294a5294a5294a5294a5294a308c6119ca118ca5094a118c6518ca319463294a5294a5294a5294a5294a5294a308ce508ce508ce5094a118c231846308c6118c231846308c6118c231846308ce508ce508ce508ce508c6118c231846308c6118c23294a5294a5294a5294a5294a5294a5294a5294a5294a528c6518ca31946328c6518ca5294a5294a5294a5294a5294a5294a5294a5294a5294a31946328c6518ca31946328c6518ca3194631846308421084210842318ca31946328c6518ca31946328c6518ca31946328c63084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084231846308ca31946328c6518ca31946328c6518ca30842108421084210842118c231846308c6118c231846308c6118c23184630842108421084210842118c231846308c6118c231846308c6118c23184630842108421084210842118c231846308c6118c231846308c6118c23184630842108421084210842118c231846308c6118c231846308c6118c23184630842108421084210842118c231846308c6118c231846308c6118c231846308421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108420f7c1ef83df07be0f7c1ef83df07be0f7c1ef83df08421084210842108420f7c1ef83df07be0f7c1ef83df07be0f7c1ef83df08421084210842108420f7c1ef83df07be0f7c1ef7b9ef73dee7bdcf7b9f08421084210842108420f7c1ef83df07be0f7bdcf7b9ef73dee7bdcf7b9f0842108421084210842107be0f7c1ef83dcf7b9ef73dee7bdcf7b9ef73dee739ce739ce739ce739ce739ce739ce739cf7b9ef73dee7bdcf7b9ce739ce739ce739ce739ce739ce739ce73dee7bdcf7b9ef73dee739ce739ce739ce739ce739ce739ce7bdae839d073a0e741ce7b9ce739ce739ce739ce739ce739ce739ce73dee7c1ce839d0739ee739ce739ce739ce739ce739ce739ce739ce739ce739ce739ad7b98e731ce639cc739ae739ce739ce739ce739ce739ce739cd6bdcc7398e731cf6b1ce6b9ce739ce739ce739ce739ce739ce739ce735ae6b5cd6b9ad735ae739ce739ce739ce739ce739ce739ce739cd6b9ad735ae6b5ac6b9ce739ce739ce739ce739ce739ce739ce735ae6b5cd6b58d6b1ad635ac6b9ad735ae6b5cd6b9ad735ae6b5cd6b9ac6b58d6b1ad635ac6b9ad735ae6b5cd6b9ad735ae6b5cd6b9ac6b58d6b1ad635ac6318c6318c6318c6b58d6b1ad635ac6b58d6b1ad635ac6318c6318c6318c6b58d6b1ad635ac6b58d6b1ad635ac6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6b58d6b1ad635ac7398e731ce639cc6318c6318c6318c6318c6318c6318c6b58d6b1ae631ac6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6b56a6316c6b56b62d6c6318c6318c6318c6318c6318c6398a639ca4318a6294c6318c6318c6318c6318c6318c6b14b5ad8b5b16b62d6c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c5ad8b5b16b62d6c5ad8b5b16b62d6c6318c6318c6318b5b16b62d4b5a96b52d6a5ad4b5a96c6318c6318c6316b62d4b5a96b52d6a5294a5294a5294b62d6c5ad8b5b16a5ad4b5a94a5294a5294a5294a5294a5ad4b5a96b52d6a5294a5296b4a5494a9295252a5294a5294a5294a5294a5292a5214a429484a94a5294a5294a5294a5294a529294a129425284a9295252a4a5494a92952529425284210842129425284a5094a1294252842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210839d073a0e741ce839ce639cc7398e731ce6318c6318c6318c63a0c6398c6318a6310c6298c6318c6318c6318a5314a6290a5214a42108421084210842106320c431884210420 >>> (5*j)) % 32
  have ok := validate b 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  interval_cases r
  · refine ⟨2, by decide, ?_⟩
    rw [ok _ (by decide),ok _ (by decide)]
    decide +kernel
  · refine ⟨6, by decide, ?_⟩
    rw [ok _ (by decide),ok _ (by decide)]
    decide +kernel
  · refine ⟨10, by decide, ?_⟩
    rw [ok _ (by decide),ok _ (by decide)]
    decide +kernel
  · refine ⟨28, by decide, ?_⟩
    rw [ok _ (by decide),ok _ (by decide)]
    decide +kernel
  · refine ⟨35, by decide, ?_⟩
    rw [ok _ (by decide),ok _ (by decide)]
    decide +kernel
  · refine ⟨66, by decide, ?_⟩
    rw [ok _ (by decide),ok _ (by decide)]
    decide +kernel
  · refine ⟨99, by decide, ?_⟩
    rw [ok _ (by decide),ok _ (by decide)]
    decide +kernel
  · refine ⟨232, by decide, ?_⟩
    rw [ok _ (by decide),ok _ (by decide)]
    decide +kernel
  · refine ⟨262, by decide, ?_⟩
    rw [ok _ (by decide),ok _ (by decide)]
    decide +kernel
  · refine ⟨360, by decide, ?_⟩
    rw [ok _ (by decide),ok _ (by decide)]
    decide +kernel
  · refine ⟨397, by decide, ?_⟩
    rw [ok _ (by decide),ok _ (by decide)]
    decide +kernel
  · refine ⟨674, by decide, ?_⟩
    rw [ok _ (by decide),ok _ (by decide)]
    decide +kernel
  · refine ⟨1105, by decide, ?_⟩
    rw [ok _ (by decide),ok _ (by decide)]
    decide +kernel
  · refine ⟨1317, by decide, ?_⟩
    rw [ok _ (by decide),ok _ (by decide)]
    decide +kernel
  · refine ⟨1590, by decide, ?_⟩
    rw [ok _ (by decide),ok _ (by decide)]
    decide +kernel
  · refine ⟨3728, by decide, ?_⟩
    rw [ok _ (by decide),ok _ (by decide)]
    decide +kernel
  · refine ⟨3969, by decide, ?_⟩
    rw [ok _ (by decide),ok _ (by decide)]
    decide +kernel
  · refine ⟨4305, by decide, ?_⟩
    rw [ok _ (by decide),ok _ (by decide)]
    decide +kernel
  · refine ⟨5005, by decide, ?_⟩
    rw [ok _ (by decide),ok _ (by decide)]
    decide +kernel
  · refine ⟨6260, by decide, ?_⟩
    rw [ok _ (by decide),ok _ (by decide)]
    decide +kernel
  · refine ⟨7401, by decide, ?_⟩
    rw [ok _ (by decide),ok _ (by decide)]
    decide +kernel

theorem power_rise (k : ℕ) (hk : 2 ≤ k) :
    ∃ i : ℕ, 0 < i ∧ a i = 2^k ∧ a (i+1) = 2^k+1 := by
  obtain ⟨P,L,R,hp,hl,hr,_,_,_,flat,jump,_⟩ := bands k hk
  exact ⟨R, by omega, flat R (by omega) le_rfl, jump⟩

theorem cross {d q r : ℕ} (hd : 2 ≤ d) (h : a q = r) (h' : a (q+1) = r+1)
    (hl : a (d*(q+1)-1) = d) (hr : a (d*(q+1)) = d) :
    a (d*(q+1)+1) = 2*r+1 ∧ (d = 2*r+1 → a (d*(q+1)+2) = 2*r+2) := by
  let x := d*(q+1)
  change a (x-1) = d at hl
  change a x = d at hr
  have hx : x = q*d+d := by unfold x; ring
  have divl : (x-1)/a (x-1) = q := by
    rw [hl]
    exact le_antisymm
      (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr
        (by rw [Nat.succ_mul]; omega)))
      ((Nat.le_div_iff_mul_le (by omega)).mpr (by omega))
  have divr : x/a x = q+1 := by
    rw [hr]
    exact Nat.mul_div_cancel_left _ (by omega)
  have step : a (x+1) = 2*r+1 := by
    have e := recurrence (x-2)
    rw [show x-2+3 = x+1 by omega,show x-2+2 = x by omega,show x-2+1 = x-1 by omega,
        divl, divr, h, h'] at e
    omega
  refine ⟨step, ?_⟩
  intro he
  have divt : (x+1)/a (x+1) = q+1 := by
    rw [step, ← he]
    exact le_antisymm
      (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr
        (by rw [Nat.succ_mul, Nat.succ_mul]; omega)))
      ((Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.succ_mul]; omega))
  have e := recurrence (x-1)
  rw [show x-1+3 = x+2 by omega,show x-1+2 = x+1 by omega,show x-1+1 = x by omega,
      divt, divr, h'] at e
  change a (x+2) = 2*r+2
  omega

theorem all_rises (even : H1) (odd : H2) (v : ℕ) (hv : 0 < v) :
    ∃ i : ℕ, 0 < i ∧ a i = v ∧ a (i+1) = v+1 := by
  induction v using Nat.strong_induction_on with
  | h v ih =>
    by_cases small : v ≤ 21
    · exact small_rises v hv small
    let r := v/2
    have hr : 11 ≤ r := by unfold r; omega
    have cases : v = 2*r ∨ v = 2*r+1 := by unfold r; omega
    obtain ⟨i,_,hi,hi'⟩ := ih r (by omega) (by omega)
    let k := Nat.log 2 r
    have l : 2^k ≤ r := Nat.pow_log_le_self 2 (by omega)
    have u : r < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
    have hk : 2 ≤ k := by
      by_contra! h
      have : 2^(k+1) ≤ 2^2 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    rcases cases with e|e
    · rcases l.eq_or_lt with z|z
      · rw [e, ← z, Nat.mul_comm, ← pow_succ]
        exact power_rise _ (by omega)
      obtain ⟨lb,ub⟩ := transition (n := i) hk (by omega) (by omega)
      obtain ⟨q,hq,hq',hl,hu⟩ := even k r hk hr z u ⟨i,lb,ub,hi,hi'⟩
      rw [e]
      exact ⟨_, by exact Nat.mul_pos (by omega : 0 < 2*r) (Nat.succ_pos q), hu,
        (cross (by omega) hq hq' hl hu).1⟩
    · have lb : 3 * 2^(k*(k+1)/2) ≤ i := by
        by_contra! h
        have := (envelope k hk).1 (i+1) (by omega)
        omega
      have ub : i < 2 * 2^((k+1)*(k+2)/2) := by
        by_contra! h
        have := (envelope (k+1) (by omega)).2 i h
        omega
      obtain ⟨q,hq,hq',hl,hu⟩ := odd k r hk hr l u ⟨i,lb,ub,hi,hi'⟩
      obtain ⟨first,second⟩ := cross (by omega) hq hq' hl hu
      rw [e]
      exact ⟨_, Nat.succ_pos _, first, second rfl⟩

theorem main : H1 → H2 → OMA.R_oeis_a335898_R1.H1 := by
  intro even odd k r hr lt
  obtain ⟨i,pos,e,_⟩ := all_rises even odd r hr
  exact ⟨i,pos,by rw [e,Nat.mod_eq_of_lt lt]⟩

end OMA.R_oeis_a335898_R1_H1_R1
