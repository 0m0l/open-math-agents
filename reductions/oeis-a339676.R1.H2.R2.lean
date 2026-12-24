import OMAReductions.R_oeis_a339676_R1

-- Reduction oeis-a339676.R1.H2.R2 of step oeis-a339676.R1.H2
-- Credit: @bravehon8690

namespace OMA.R_oeis_a339676_R1_H2_R2

open Finset

/-- A change of one decimal digit is a unit modulo 121. -/
theorem digit_unique {C D x y : ℕ} (hc : ¬121 ∣ C) (hx : x < 10) (hy : y < 10)
    (ux : 121 ∣ C*x + D) (uy : 121 ∣ C*y + D) : x = y := by
  have cp : ∀ d : Fin 10, d.val ≠ 0 → Nat.Coprime d.val 121 := by decide
  have aux (a b : ℕ) (h : a < b) (hb : b < 10)
      (ha' : 121 ∣ C*a + D) (hb' : 121 ∣ C*b + D) : False := by
    have hsub := Nat.dvd_sub hb' ha'
    rw [show C*b + D - (C*a + D) = C*b - C*a by omega,← Nat.mul_sub] at hsub
    have co := cp ⟨b-a,by omega⟩ (by simp; omega)
    exact hc (co.symm.dvd_of_dvd_mul_right hsub)
  rcases lt_trichotomy x y with h|h|h
  · exact (aux x y h hy ux uy).elim
  · exact h
  exact (aux y x h hx uy ux).elim

theorem decode {C D x : ℕ} (hc : ¬121 ∣ C) (hx : x < 10)
    (ux : 121 ∣ C*x + D) :
    (∑ u ∈ (range 10).filter (fun u => 121 ∣ C*u + D), u) = x := by
  apply sum_eq_single_of_mem x (mem_filter.mpr ⟨mem_range.mpr hx,ux⟩)
  intro y hy hne
  obtain ⟨hb,hd⟩ := mem_filter.mp hy
  exact (hne (digit_unique hc (mem_range.mp hb) hx hd ux)).elim

theorem switch_pair (l : ℕ) (ha : 121 ∣ 1 + 10^(l+3)) :
    ¬121 ∣ 10 * (1 + 10^(l+1)) := by
  intro hb
  have h := Nat.dvd_sub (dvd_mul_of_dvd_left hb 10) ha
  rw [show 10 * (1 + 10^(l+1)) * 10 = 1 + 10^(l+3) + 99 by ring,
      Nat.add_sub_cancel_left] at h
  exact (by decide : ¬121 ∣ 99) h

theorem reduce_exponent (k : ℕ) (hk : 5 ≤ k) :
    ∃ d : ℕ, d ∣ k ∧ 5 ≤ d ∧ (d.Prime ∨ d = 6 ∨ d = 8 ∨ d = 9) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases prime : k.Prime
    · exact ⟨k,dvd_refl _,hk,.inl prime⟩
    obtain ⟨a,ha,la,ua⟩ := (Nat.not_prime_iff_exists_dvd_lt (by omega : 2 ≤ k)).mp prime
    have lift (m : ℕ) (hm : m ∣ k) (ml : 5 ≤ m) (mu : m < k) :
        ∃ d : ℕ, d ∣ k ∧ 5 ≤ d ∧ (d.Prime ∨ d = 6 ∨ d = 8 ∨ d = 9) := by
      obtain ⟨d,hd,lo,good⟩ := ih m mu ml
      exact ⟨d,hd.trans hm,lo,good⟩
    by_cases h5 : 5 ≤ a
    · exact lift a ha h5 ua
    obtain ⟨b,hb⟩ := ha
    have lb : 2 ≤ b := by
      by_contra bad
      have : b = 0 ∨ b = 1 := by omega
      rcases this with rfl | rfl <;> simp at hb <;> omega
    by_cases hb5 : 5 ≤ b
    · apply lift b ⟨a,by rw [hb,mul_comm]⟩ hb5
      nlinarith
    have alt : k = 6 ∨ k = 8 ∨ k = 9 ∨ k = 12 ∨ k = 16 := by
      interval_cases a <;> interval_cases b <;> omega
    rcases alt with rfl|rfl|rfl|rfl|rfl
    · exact ⟨6,by decide⟩
    · exact ⟨8,by decide⟩
    · exact ⟨9,by decide⟩
    · exact ⟨6,by decide⟩
    exact ⟨8,by decide⟩

theorem even_dvd {l : List ℕ} (h : l.Palindrome) (he : l.length % 2 = 0) :
    11 ∣ Nat.ofDigits 10 l := by
  induction h with
  | nil => simp
  | singleton => simp at he
  | @cons_concat a l h ih =>
    simp only [List.length_cons,List.length_append,List.length_nil] at he
    have e : l.length % 2 = 0 := by omega
    have u : 10 ^ l.length ≡ 1 [MOD 11] := by
      have hpow := (show 10^2 ≡ 1 [MOD 11] by decide).pow (l.length/2)
      rw [← pow_mul,show 2*(l.length/2) = l.length by omega,one_pow] at hpow
      exact hpow
    have dv : 11 ∣ 1 + 10 * 10^l.length := by
      apply Nat.modEq_zero_iff_dvd.mp
      exact ((Nat.ModEq.refl 1).add (u.mul_left 10)).trans (by decide)
    rw [Nat.ofDigits_cons,Nat.ofDigits_append,Nat.ofDigits_cons,Nat.ofDigits_nil]
    rw [show a + 10 * (Nat.ofDigits 10 l + 10^l.length * (a + 10 * 0)) =
      (1 + 10 * 10^l.length) * a + 10 * Nat.ofDigits 10 l by ring]
    exact dvd_add (dvd_mul_of_dvd_left dv a) (dvd_mul_of_dvd_right (ih e) 10)

theorem frame {N : ℕ} (low : 1000 ≤ N)
    (pal : (Nat.digits 10 N).reverse = Nat.digits 10 N) :
    ∃ (l : List ℕ) (x y : ℕ), l.reverse = l ∧ (∀ z ∈ l, z < 10) ∧
      x < 10 ∧ y < 10 ∧
      N = (1 + 10^(l.length+3))*x + 10*(1 + 10^(l.length+1))*y + 100*Nat.ofDigits 10 l := by
  have len : 4 ≤ (Nat.digits 10 N).length := by
    rw [Nat.length_digits 10 N (by decide) (by omega)]
    have h := Nat.log_mono_right (b := 10) low
    rw [show Nat.log 10 1000 = 3 by decide] at h
    omega
  have val := Nat.ofDigits_digits 10 N
  have bound : ∀ z ∈ Nat.digits 10 N, z < 10 :=
    fun _ h => Nat.digits_lt_base (by decide) h
  have aux (w : List ℕ) (hw : w.Palindrome) (hl : 4 ≤ w.length)
      (b : ∀ z ∈ w, z < 10) (e : Nat.ofDigits 10 w = N) :
      ∃ (l : List ℕ) (x y : ℕ), l.reverse = l ∧ (∀ z ∈ l, z < 10) ∧
        x < 10 ∧ y < 10 ∧
        N = (1 + 10^(l.length+3))*x + 10*(1 + 10^(l.length+1))*y + 100*Nat.ofDigits 10 l := by
    cases hw with
    | nil => simp at hl
    | singleton => simp at hl
    | cons_concat x mid =>
      cases mid with
      | nil => simp at hl
      | singleton => simp at hl
      | @cons_concat y l inner =>
        refine ⟨l,x,y,inner.reverse_eq,fun z hz => b z (by simp [hz]),b x (by simp),b y (by simp),?_⟩
        rw [← e]
        simp only [Nat.ofDigits_cons,Nat.ofDigits_append,Nat.ofDigits_nil,
          List.length_cons,List.length_append,List.length_nil]
        ring
  exact aux _ (List.Palindrome.of_reverse_eq pal) len bound val

theorem no_zero {N : ℕ} (pos : 0 < N)
    (pal : (Nat.digits 10 N).reverse = Nat.digits 10 N) : ¬10 ∣ N := by
  intro bad
  have h := Nat.digits_of_two_le_of_pos (by decide : 2 ≤ 10) pos
  rw [Nat.mod_eq_zero_of_dvd bad] at h
  have last : ∀ hne : Nat.digits 10 N ≠ [], (Nat.digits 10 N).getLast hne ≠ 0 :=
    fun _ => Nat.getLast_digit_ne_zero 10 pos.ne'
  have rev : (Nat.digits 10 N).reverse = 0 :: Nat.digits 10 (N / 10) := pal.trans h
  have nz : (Nat.digits 10 N).reverse ≠ [] := by rw [rev]; simp
  have hh := List.head_reverse nz
  apply last (Nat.digits_ne_nil_iff_ne_zero.mpr pos.ne')
  rw [← hh]
  simp [rev]

open OMA.S_oeis_a339676

/-- Outside multiples of eleven only odd lengths need consideration. -/
def H1 : Prop :=
  ∀ b d : ℕ, 1 < b → 5 ≤ d → (d.Prime ∨ d = 6 ∨ d = 8 ∨ d = 9) →
    1000 ≤ b^d → ¬10 ∣ b → ¬11 ∣ b →
    (Nat.digits 10 (b^d)).length % 2 = 1 → ¬ IsPalindrome (b^d)

/-- At multiples of eleven, choose one digit freely. Recover the other from
the center word by summing a set of size at most one. -/
def H2 : Prop :=
  ∀ b d : ℕ, 1 < b → 5 ≤ d → (d.Prime ∨ d = 6 ∨ d = 8 ∨ d = 9) →
    1000 ≤ b^d → ¬10 ∣ b → 11 ∣ b →
    ∀ l : List ℕ, l.reverse = l → (∀ z ∈ l, z < 10) →
    let A := 1 + 10^(l.length+3)
    let B := 10*(1 + 10^(l.length+1))
    let C := if 121 ∣ A then B else A
    let F := if 121 ∣ A then A else B
    ∀ y : ℕ, y < 10 →
      let D := F*y + 100*Nat.ofDigits 10 l
      let S := (range 10).filter (fun u => 121 ∣ C*u+D)
      S.Nonempty → b^d ≠ C*(∑ u ∈ S, u) + D

theorem main : H1 → H2 → OMA.R_oeis_a339676_R1.H2 := by
  intro oddCase multCase n k hn hk out pal
  have low : 1000 ≤ n^k := by
    rcases out with h|h
    · exact (show 1000 ≤ 26^5 by decide).trans
        ((Nat.pow_le_pow_left h 5).trans (Nat.pow_le_pow_right (by omega) hk))
    · exact (show 1000 ≤ 2^11 by decide).trans
        ((Nat.pow_le_pow_left hn 11).trans (Nat.pow_le_pow_right (by omega) h))
  obtain ⟨d,hd,h5,good⟩ := reduce_exponent k hk
  obtain ⟨r,er⟩ := hd
  let b := n^r
  have hb : 1 < b := Nat.one_lt_pow (by intro e; rw [e,mul_zero] at er; omega) hn
  have e : n^k = b^d := by rw [er,mul_comm,pow_mul]
  rw [e] at low pal
  have nz : ¬10 ∣ b := fun he => no_zero (by omega : 0 < b^d) pal
    (he.trans (dvd_pow_self b (by omega : d ≠ 0)))
  by_cases div : 11 ∣ b
  · obtain ⟨l,x,y,pl,bl,hx,hy,value⟩ := frame low pal
    have dv : 121 ∣ b^d :=
      ((Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mpr div).trans (Nat.pow_dvd_pow b (by omega))
    have avoid := multCase b d hb h5 good low nz div l pl bl
    let A := 1 + 10^(l.length+3)
    let B := 10*(1 + 10^(l.length+1))
    let v := 100*Nat.ofDigits 10 l
    change b^d = A*x+B*y+v at value
    by_cases ha : 121 ∣ 1 + 10^(l.length+3)
    · simp only [ha,if_true] at avoid
      have eq : b^d = B*y+(A*x+v) := by rw [value]; ring
      rw [eq] at dv
      apply avoid x hx ⟨y,mem_filter.mpr ⟨mem_range.mpr hy,dv⟩⟩
      rw [decode (switch_pair l.length ha) hy dv]
      exact eq
    simp only [ha,if_false] at avoid
    rw [add_assoc] at value
    rw [value] at dv
    apply avoid y hy ⟨x,mem_filter.mpr ⟨mem_range.mpr hx,dv⟩⟩
    rw [decode ha hx dv]
    exact value
  refine oddCase b d hb h5 good low nz div ?_ pal
  by_contra h
  have even := even_dvd (List.Palindrome.of_reverse_eq
    (show (Nat.digits 10 (b^d)).reverse = Nat.digits 10 (b^d) from pal)) (by omega)
  rw [Nat.ofDigits_digits] at even
  exact div ((by decide : Nat.Prime 11).dvd_of_dvd_pow even)

end OMA.R_oeis_a339676_R1_H2_R2
