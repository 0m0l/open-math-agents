import OMAReductions.R_Erdos931_erdos_931_variants_exists_prime_R3_H1_R1
import Mathlib

-- Step Erdos931.erdos_931.variants.exists_prime.R3.H1.R1.H2: hypothesis H2 of reduction Erdos931.erdos_931.variants.exists_prime.R3.H1.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open Finset


namespace OMA.AuxStep

structure Good (a b n : ℕ) : Prop where
  low : a < n
  high : n < 100000
  base : n ∣ b.factorial ^ 18
  odd : 2*n+1 ∣ (2*b-1).factorial ^ 18
  run : ∀ i : ℕ, 1 ≤ i → i ≤ a →
    (b ≤ 2*i → (n+i) ∣ (2*a+b-2).factorial ^ 18) ∧ ¬ (n+i).Prime

lemma q0 {x : ℕ} (hx : 2 ≤ x) (hu : x < 100080)
    (h : Nat.gcd x (min 317 (x-1)).factorial = 1) : x.Prime := by
  by_contra hn
  have sq := Nat.minFac_sq_le_self (by omega : 0 < x) hn
  have hp := Nat.minFac_prime (by omega : x ≠ 1)
  have hl : x.minFac ≤ min 317 (x-1) := by
    have := hp.two_le
    apply le_min
    · nlinarith
    · have : x.minFac < x := by nlinarith
      omega
  have hd := Nat.dvd_gcd (Nat.minFac_dvd x) (Nat.dvd_factorial hp.pos hl)
  rw [h] at hd
  exact hp.ne_one (Nat.eq_one_of_dvd_one hd)


def q1 (a b n : ℕ) : ℕ → Bool
  | 0 => false
  | i+1 =>
    let x := n+(i+1)
    (if b ≤ 2*(i+1) ∧ 2*a+b-2 < x then
      (2*a+b-2).factorial ^ 18 % x != 0
    else Nat.gcd x (min 317 (x-1)).factorial == 1) || q1 a b n i

lemma q2 {a b n : ℕ} (g : Good a b n) (ha : a ≤ 80) (i : ℕ) (hi : i ≤ a) :
    q1 a b n i = false := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [q1, ih (by omega), Bool.or_false]
    obtain ⟨hd,hp⟩ := g.run (i+1) (by omega) hi
    have := g.low
    have := g.high
    split
    · rename_i h
      simp [Nat.mod_eq_zero_of_dvd (hd h.1)]
    · by_contra! h
      exact hp (q0 (by omega) (by omega) (by simpa using h))

def q3 (a b n : ℕ) : Bool :=
  n ≤ a || b.factorial ^ 18 % n != 0 ||
    (2*b-1).factorial ^ 18 % (2*n+1) != 0 || q1 a b n a

lemma q4 {a b n : ℕ} (g : Good a b n) (ha : a ≤ 80) : q3 a b n = false := by
  simp [q3, Nat.not_le.mpr g.low, Nat.mod_eq_zero_of_dvd g.base,
    Nat.mod_eq_zero_of_dvd g.odd, q2 g ha a le_rfl]

def q5 (n : ℕ) : Bool :=
  (79 : ℕ).factorial ^ 18 % n != 0 || (157 : ℕ).factorial ^ 18 % (2*n+1) != 0 ||
    (q3 3 4 n && q3 5 8 n && q3 9 14 n && q3 15 24 n && q3 25 40 n && q3 41 64 n && q3 65 79 n)

def q6 : ℕ → ℕ → Bool
  | 0, l => q5 l
  | d+1, l => q6 d l && q6 d (l + 2^d)

lemma q7 {n d l : ℕ} (hl : l ≤ n) (hu : n < l+2^d)
    (h : q6 d l = true) : q5 n = true := by
  induction d generalizing l with
  | zero =>
    rw [pow_zero] at hu
    rwa [show n = l by omega]
  | succ d ih =>
    rw [q6, Bool.and_eq_true] at h
    rw [pow_succ] at hu
    by_cases hn : n < l+2^d
    · exact ih hl hn h.1
    · exact ih (by omega) (by omega) h.2


lemma q8 {d l r : ℕ} (h : q6 d l = true) (h' : q6 d r = true)
    (e : l+2^d = r) : q6 (d+1) l = true := by
  rw [q6, e, h, h', Bool.and_self]

lemma q9 : q6 7 4 = true := by decide +kernel
lemma q10 : q6 7 132 = true := by decide +kernel
lemma q11 : q6 8 4 = true := q8 q9 q10 (by decide)
lemma q12 : q6 7 260 = true := by decide +kernel
lemma q13 : q6 7 388 = true := by decide +kernel
lemma q14 : q6 8 260 = true := q8 q12 q13 (by decide)
lemma q15 : q6 9 4 = true := q8 q11 q14 (by decide)
lemma q16 : q6 7 516 = true := by decide +kernel
lemma q17 : q6 7 644 = true := by decide +kernel
lemma q18 : q6 8 516 = true := q8 q16 q17 (by decide)
lemma q19 : q6 7 772 = true := by decide +kernel
lemma q20 : q6 7 900 = true := by decide +kernel
lemma q21 : q6 8 772 = true := q8 q19 q20 (by decide)
lemma q22 : q6 9 516 = true := q8 q18 q21 (by decide)
lemma q23 : q6 10 4 = true := q8 q15 q22 (by decide)
lemma q24 : q6 9 1028 = true := by decide +kernel
lemma q25 : q6 9 1540 = true := by decide +kernel
lemma q26 : q6 10 1028 = true := q8 q24 q25 (by decide)
lemma q27 : q6 11 4 = true := q8 q23 q26 (by decide)
lemma q28 : q6 9 2052 = true := by decide +kernel
lemma q29 : q6 9 2564 = true := by decide +kernel
lemma q30 : q6 10 2052 = true := q8 q28 q29 (by decide)
lemma q31 : q6 9 3076 = true := by decide +kernel
lemma q32 : q6 9 3588 = true := by decide +kernel
lemma q33 : q6 10 3076 = true := q8 q31 q32 (by decide)
lemma q34 : q6 11 2052 = true := q8 q30 q33 (by decide)
lemma q35 : q6 12 4 = true := q8 q27 q34 (by decide)
lemma q36 : q6 9 4100 = true := by decide +kernel
lemma q37 : q6 9 4612 = true := by decide +kernel
lemma q38 : q6 10 4100 = true := q8 q36 q37 (by decide)
lemma q39 : q6 9 5124 = true := by decide +kernel
lemma q40 : q6 9 5636 = true := by decide +kernel
lemma q41 : q6 10 5124 = true := q8 q39 q40 (by decide)
lemma q42 : q6 11 4100 = true := q8 q38 q41 (by decide)
lemma q43 : q6 9 6148 = true := by decide +kernel
lemma q44 : q6 9 6660 = true := by decide +kernel
lemma q45 : q6 10 6148 = true := q8 q43 q44 (by decide)
lemma q46 : q6 9 7172 = true := by decide +kernel
lemma q47 : q6 9 7684 = true := by decide +kernel
lemma q48 : q6 10 7172 = true := q8 q46 q47 (by decide)
lemma q49 : q6 11 6148 = true := q8 q45 q48 (by decide)
lemma q50 : q6 12 4100 = true := q8 q42 q49 (by decide)
lemma q51 : q6 13 4 = true := q8 q35 q50 (by decide)
lemma q52 : q6 10 8196 = true := by decide +kernel
lemma q53 : q6 10 9220 = true := by decide +kernel
lemma q54 : q6 11 8196 = true := q8 q52 q53 (by decide)
lemma q55 : q6 10 10244 = true := by decide +kernel
lemma q56 : q6 10 11268 = true := by decide +kernel
lemma q57 : q6 11 10244 = true := q8 q55 q56 (by decide)
lemma q58 : q6 12 8196 = true := q8 q54 q57 (by decide)
lemma q59 : q6 10 12292 = true := by decide +kernel
lemma q60 : q6 10 13316 = true := by decide +kernel
lemma q61 : q6 11 12292 = true := q8 q59 q60 (by decide)
lemma q62 : q6 10 14340 = true := by decide +kernel
lemma q63 : q6 10 15364 = true := by decide +kernel
lemma q64 : q6 11 14340 = true := q8 q62 q63 (by decide)
lemma q65 : q6 12 12292 = true := q8 q61 q64 (by decide)
lemma q66 : q6 13 8196 = true := q8 q58 q65 (by decide)
lemma q67 : q6 14 4 = true := q8 q51 q66 (by decide)
lemma q68 : q6 10 16388 = true := by decide +kernel
lemma q69 : q6 10 17412 = true := by decide +kernel
lemma q70 : q6 11 16388 = true := q8 q68 q69 (by decide)
lemma q71 : q6 10 18436 = true := by decide +kernel
lemma q72 : q6 10 19460 = true := by decide +kernel
lemma q73 : q6 11 18436 = true := q8 q71 q72 (by decide)
lemma q74 : q6 12 16388 = true := q8 q70 q73 (by decide)
lemma q75 : q6 10 20484 = true := by decide +kernel
lemma q76 : q6 10 21508 = true := by decide +kernel
lemma q77 : q6 11 20484 = true := q8 q75 q76 (by decide)
lemma q78 : q6 10 22532 = true := by decide +kernel
lemma q79 : q6 10 23556 = true := by decide +kernel
lemma q80 : q6 11 22532 = true := q8 q78 q79 (by decide)
lemma q81 : q6 12 20484 = true := q8 q77 q80 (by decide)
lemma q82 : q6 13 16388 = true := q8 q74 q81 (by decide)
lemma q83 : q6 10 24580 = true := by decide +kernel
lemma q84 : q6 10 25604 = true := by decide +kernel
lemma q85 : q6 11 24580 = true := q8 q83 q84 (by decide)
lemma q86 : q6 10 26628 = true := by decide +kernel
lemma q87 : q6 10 27652 = true := by decide +kernel
lemma q88 : q6 11 26628 = true := q8 q86 q87 (by decide)
lemma q89 : q6 12 24580 = true := q8 q85 q88 (by decide)
lemma q90 : q6 10 28676 = true := by decide +kernel
lemma q91 : q6 10 29700 = true := by decide +kernel
lemma q92 : q6 11 28676 = true := q8 q90 q91 (by decide)
lemma q93 : q6 10 30724 = true := by decide +kernel
lemma q94 : q6 10 31748 = true := by decide +kernel
lemma q95 : q6 11 30724 = true := q8 q93 q94 (by decide)
lemma q96 : q6 12 28676 = true := q8 q92 q95 (by decide)
lemma q97 : q6 13 24580 = true := q8 q89 q96 (by decide)
lemma q98 : q6 14 16388 = true := q8 q82 q97 (by decide)
lemma q99 : q6 15 4 = true := q8 q67 q98 (by decide)
lemma q100 : q6 10 32772 = true := by decide +kernel
lemma q101 : q6 10 33796 = true := by decide +kernel
lemma q102 : q6 11 32772 = true := q8 q100 q101 (by decide)
lemma q103 : q6 10 34820 = true := by decide +kernel
lemma q104 : q6 10 35844 = true := by decide +kernel
lemma q105 : q6 11 34820 = true := q8 q103 q104 (by decide)
lemma q106 : q6 12 32772 = true := q8 q102 q105 (by decide)
lemma q107 : q6 10 36868 = true := by decide +kernel
lemma q108 : q6 10 37892 = true := by decide +kernel
lemma q109 : q6 11 36868 = true := q8 q107 q108 (by decide)
lemma q110 : q6 10 38916 = true := by decide +kernel
lemma q111 : q6 10 39940 = true := by decide +kernel
lemma q112 : q6 11 38916 = true := q8 q110 q111 (by decide)
lemma q113 : q6 12 36868 = true := q8 q109 q112 (by decide)
lemma q114 : q6 13 32772 = true := q8 q106 q113 (by decide)
lemma q115 : q6 10 40964 = true := by decide +kernel
lemma q116 : q6 10 41988 = true := by decide +kernel
lemma q117 : q6 11 40964 = true := q8 q115 q116 (by decide)
lemma q118 : q6 10 43012 = true := by decide +kernel
lemma q119 : q6 10 44036 = true := by decide +kernel
lemma q120 : q6 11 43012 = true := q8 q118 q119 (by decide)
lemma q121 : q6 12 40964 = true := q8 q117 q120 (by decide)
lemma q122 : q6 10 45060 = true := by decide +kernel
lemma q123 : q6 10 46084 = true := by decide +kernel
lemma q124 : q6 11 45060 = true := q8 q122 q123 (by decide)
lemma q125 : q6 10 47108 = true := by decide +kernel
lemma q126 : q6 10 48132 = true := by decide +kernel
lemma q127 : q6 11 47108 = true := q8 q125 q126 (by decide)
lemma q128 : q6 12 45060 = true := q8 q124 q127 (by decide)
lemma q129 : q6 13 40964 = true := q8 q121 q128 (by decide)
lemma q130 : q6 14 32772 = true := q8 q114 q129 (by decide)
lemma q131 : q6 10 49156 = true := by decide +kernel
lemma q132 : q6 10 50180 = true := by decide +kernel
lemma q133 : q6 11 49156 = true := q8 q131 q132 (by decide)
lemma q134 : q6 10 51204 = true := by decide +kernel
lemma q135 : q6 10 52228 = true := by decide +kernel
lemma q136 : q6 11 51204 = true := q8 q134 q135 (by decide)
lemma q137 : q6 12 49156 = true := q8 q133 q136 (by decide)
lemma q138 : q6 10 53252 = true := by decide +kernel
lemma q139 : q6 10 54276 = true := by decide +kernel
lemma q140 : q6 11 53252 = true := q8 q138 q139 (by decide)
lemma q141 : q6 10 55300 = true := by decide +kernel
lemma q142 : q6 10 56324 = true := by decide +kernel
lemma q143 : q6 11 55300 = true := q8 q141 q142 (by decide)
lemma q144 : q6 12 53252 = true := q8 q140 q143 (by decide)
lemma q145 : q6 13 49156 = true := q8 q137 q144 (by decide)
lemma q146 : q6 10 57348 = true := by decide +kernel
lemma q147 : q6 10 58372 = true := by decide +kernel
lemma q148 : q6 11 57348 = true := q8 q146 q147 (by decide)
lemma q149 : q6 10 59396 = true := by decide +kernel
lemma q150 : q6 10 60420 = true := by decide +kernel
lemma q151 : q6 11 59396 = true := q8 q149 q150 (by decide)
lemma q152 : q6 12 57348 = true := q8 q148 q151 (by decide)
lemma q153 : q6 10 61444 = true := by decide +kernel
lemma q154 : q6 10 62468 = true := by decide +kernel
lemma q155 : q6 11 61444 = true := q8 q153 q154 (by decide)
lemma q156 : q6 10 63492 = true := by decide +kernel
lemma q157 : q6 10 64516 = true := by decide +kernel
lemma q158 : q6 11 63492 = true := q8 q156 q157 (by decide)
lemma q159 : q6 12 61444 = true := q8 q155 q158 (by decide)
lemma q160 : q6 13 57348 = true := q8 q152 q159 (by decide)
lemma q161 : q6 14 49156 = true := q8 q145 q160 (by decide)
lemma q162 : q6 15 32772 = true := q8 q130 q161 (by decide)
lemma q163 : q6 16 4 = true := q8 q99 q162 (by decide)
lemma q164 : q6 10 65540 = true := by decide +kernel
lemma q165 : q6 10 66564 = true := by decide +kernel
lemma q166 : q6 11 65540 = true := q8 q164 q165 (by decide)
lemma q167 : q6 10 67588 = true := by decide +kernel
lemma q168 : q6 10 68612 = true := by decide +kernel
lemma q169 : q6 11 67588 = true := q8 q167 q168 (by decide)
lemma q170 : q6 12 65540 = true := q8 q166 q169 (by decide)
lemma q171 : q6 10 69636 = true := by decide +kernel
lemma q172 : q6 10 70660 = true := by decide +kernel
lemma q173 : q6 11 69636 = true := q8 q171 q172 (by decide)
lemma q174 : q6 10 71684 = true := by decide +kernel
lemma q175 : q6 10 72708 = true := by decide +kernel
lemma q176 : q6 11 71684 = true := q8 q174 q175 (by decide)
lemma q177 : q6 12 69636 = true := q8 q173 q176 (by decide)
lemma q178 : q6 13 65540 = true := q8 q170 q177 (by decide)
lemma q179 : q6 10 73732 = true := by decide +kernel
lemma q180 : q6 10 74756 = true := by decide +kernel
lemma q181 : q6 11 73732 = true := q8 q179 q180 (by decide)
lemma q182 : q6 10 75780 = true := by decide +kernel
lemma q183 : q6 10 76804 = true := by decide +kernel
lemma q184 : q6 11 75780 = true := q8 q182 q183 (by decide)
lemma q185 : q6 12 73732 = true := q8 q181 q184 (by decide)
lemma q186 : q6 10 77828 = true := by decide +kernel
lemma q187 : q6 10 78852 = true := by decide +kernel
lemma q188 : q6 11 77828 = true := q8 q186 q187 (by decide)
lemma q189 : q6 10 79876 = true := by decide +kernel
lemma q190 : q6 10 80900 = true := by decide +kernel
lemma q191 : q6 11 79876 = true := q8 q189 q190 (by decide)
lemma q192 : q6 12 77828 = true := q8 q188 q191 (by decide)
lemma q193 : q6 13 73732 = true := q8 q185 q192 (by decide)
lemma q194 : q6 14 65540 = true := q8 q178 q193 (by decide)
lemma q195 : q6 10 81924 = true := by decide +kernel
lemma q196 : q6 10 82948 = true := by decide +kernel
lemma q197 : q6 11 81924 = true := q8 q195 q196 (by decide)
lemma q198 : q6 10 83972 = true := by decide +kernel
lemma q199 : q6 10 84996 = true := by decide +kernel
lemma q200 : q6 11 83972 = true := q8 q198 q199 (by decide)
lemma q201 : q6 12 81924 = true := q8 q197 q200 (by decide)
lemma q202 : q6 10 86020 = true := by decide +kernel
lemma q203 : q6 10 87044 = true := by decide +kernel
lemma q204 : q6 11 86020 = true := q8 q202 q203 (by decide)
lemma q205 : q6 10 88068 = true := by decide +kernel
lemma q206 : q6 10 89092 = true := by decide +kernel
lemma q207 : q6 11 88068 = true := q8 q205 q206 (by decide)
lemma q208 : q6 12 86020 = true := q8 q204 q207 (by decide)
lemma q209 : q6 13 81924 = true := q8 q201 q208 (by decide)
lemma q210 : q6 10 90116 = true := by decide +kernel
lemma q211 : q6 10 91140 = true := by decide +kernel
lemma q212 : q6 11 90116 = true := q8 q210 q211 (by decide)
lemma q213 : q6 10 92164 = true := by decide +kernel
lemma q214 : q6 10 93188 = true := by decide +kernel
lemma q215 : q6 11 92164 = true := q8 q213 q214 (by decide)
lemma q216 : q6 12 90116 = true := q8 q212 q215 (by decide)
lemma q217 : q6 10 94212 = true := by decide +kernel
lemma q218 : q6 10 95236 = true := by decide +kernel
lemma q219 : q6 11 94212 = true := q8 q217 q218 (by decide)
lemma q220 : q6 10 96260 = true := by decide +kernel
lemma q221 : q6 10 97284 = true := by decide +kernel
lemma q222 : q6 11 96260 = true := q8 q220 q221 (by decide)
lemma q223 : q6 12 94212 = true := q8 q219 q222 (by decide)
lemma q224 : q6 13 90116 = true := q8 q216 q223 (by decide)
lemma q225 : q6 14 81924 = true := q8 q209 q224 (by decide)
lemma q226 : q6 15 65540 = true := q8 q194 q225 (by decide)
lemma q227 : q6 10 98308 = true := by decide +kernel
lemma q228 : q6 10 99332 = true := by decide +kernel
lemma q229 : q6 11 98308 = true := q8 q227 q228 (by decide)
lemma q230 : q6 10 100356 = true := by decide +kernel
lemma q231 : q6 10 101380 = true := by decide +kernel
lemma q232 : q6 11 100356 = true := q8 q230 q231 (by decide)
lemma q233 : q6 12 98308 = true := q8 q229 q232 (by decide)
lemma q234 : q6 10 102404 = true := by decide +kernel
lemma q235 : q6 10 103428 = true := by decide +kernel
lemma q236 : q6 11 102404 = true := q8 q234 q235 (by decide)
lemma q237 : q6 10 104452 = true := by decide +kernel
lemma q238 : q6 10 105476 = true := by decide +kernel
lemma q239 : q6 11 104452 = true := q8 q237 q238 (by decide)
lemma q240 : q6 12 102404 = true := q8 q236 q239 (by decide)
lemma q241 : q6 13 98308 = true := q8 q233 q240 (by decide)
lemma q242 : q6 10 106500 = true := by decide +kernel
lemma q243 : q6 10 107524 = true := by decide +kernel
lemma q244 : q6 11 106500 = true := q8 q242 q243 (by decide)
lemma q245 : q6 10 108548 = true := by decide +kernel
lemma q246 : q6 10 109572 = true := by decide +kernel
lemma q247 : q6 11 108548 = true := q8 q245 q246 (by decide)
lemma q248 : q6 12 106500 = true := q8 q244 q247 (by decide)
lemma q249 : q6 10 110596 = true := by decide +kernel
lemma q250 : q6 10 111620 = true := by decide +kernel
lemma q251 : q6 11 110596 = true := q8 q249 q250 (by decide)
lemma q252 : q6 10 112644 = true := by decide +kernel
lemma q253 : q6 10 113668 = true := by decide +kernel
lemma q254 : q6 11 112644 = true := q8 q252 q253 (by decide)
lemma q255 : q6 12 110596 = true := q8 q251 q254 (by decide)
lemma q256 : q6 13 106500 = true := q8 q248 q255 (by decide)
lemma q257 : q6 14 98308 = true := q8 q241 q256 (by decide)
lemma q258 : q6 10 114692 = true := by decide +kernel
lemma q259 : q6 10 115716 = true := by decide +kernel
lemma q260 : q6 11 114692 = true := q8 q258 q259 (by decide)
lemma q261 : q6 10 116740 = true := by decide +kernel
lemma q262 : q6 10 117764 = true := by decide +kernel
lemma q263 : q6 11 116740 = true := q8 q261 q262 (by decide)
lemma q264 : q6 12 114692 = true := q8 q260 q263 (by decide)
lemma q265 : q6 10 118788 = true := by decide +kernel
lemma q266 : q6 10 119812 = true := by decide +kernel
lemma q267 : q6 11 118788 = true := q8 q265 q266 (by decide)
lemma q268 : q6 10 120836 = true := by decide +kernel
lemma q269 : q6 10 121860 = true := by decide +kernel
lemma q270 : q6 11 120836 = true := q8 q268 q269 (by decide)
lemma q271 : q6 12 118788 = true := q8 q267 q270 (by decide)
lemma q272 : q6 13 114692 = true := q8 q264 q271 (by decide)
lemma q273 : q6 10 122884 = true := by decide +kernel
lemma q274 : q6 10 123908 = true := by decide +kernel
lemma q275 : q6 11 122884 = true := q8 q273 q274 (by decide)
lemma q276 : q6 10 124932 = true := by decide +kernel
lemma q277 : q6 10 125956 = true := by decide +kernel
lemma q278 : q6 11 124932 = true := q8 q276 q277 (by decide)
lemma q279 : q6 12 122884 = true := q8 q275 q278 (by decide)
lemma q280 : q6 10 126980 = true := by decide +kernel
lemma q281 : q6 10 128004 = true := by decide +kernel
lemma q282 : q6 11 126980 = true := q8 q280 q281 (by decide)
lemma q283 : q6 10 129028 = true := by decide +kernel
lemma q284 : q6 10 130052 = true := by decide +kernel
lemma q285 : q6 11 129028 = true := q8 q283 q284 (by decide)
lemma q286 : q6 12 126980 = true := q8 q282 q285 (by decide)
lemma q287 : q6 13 122884 = true := q8 q279 q286 (by decide)
lemma q288 : q6 14 114692 = true := q8 q272 q287 (by decide)
lemma q289 : q6 15 98308 = true := q8 q257 q288 (by decide)
lemma q290 : q6 16 65540 = true := q8 q226 q289 (by decide)
lemma q291 : q6 17 4 = true := q8 q163 q290 (by decide)

lemma q292 {a b n : ℕ} (g : Good a b n) (ha : 3 ≤ a) (hb : b ≤ 79) :
    (q3 3 4 n && q3 5 8 n && q3 9 14 n && q3 15 24 n &&
    q3 25 40 n && q3 41 64 n && q3 65 79 n) = true := by
  have hn := g.low
  have hu := g.high
  have h := q7 (n := n) (by omega) (by omega) q291
  have hd : n ∣ (79 : ℕ).factorial ^ 18 :=
    g.base.trans (pow_dvd_pow_of_dvd (Nat.factorial_dvd_factorial hb) _)
  have he : 2*n+1 ∣ (157 : ℕ).factorial ^ 18 :=
    g.odd.trans (pow_dvd_pow_of_dvd (Nat.factorial_dvd_factorial (by omega)) _)
  unfold q5 at h
  simp only [Nat.mod_eq_zero_of_dvd hd, Nat.mod_eq_zero_of_dvd he, bne_self_eq_false,
    Bool.false_or] at h
  exact h

lemma q293 {n : ℕ} (h : Good 3 4 n) : False := by
  have H := q292 h (by decide) (by decide)
  simp [q4 h (by decide)] at H

lemma q294 {n : ℕ} (h : Good 5 8 n) : False := by
  have H := q292 h (by decide) (by decide)
  simp [q4 h (by decide)] at H

lemma q295 {n : ℕ} (h : Good 9 14 n) : False := by
  have H := q292 h (by decide) (by decide)
  simp [q4 h (by decide)] at H

lemma q296 {n : ℕ} (h : Good 15 24 n) : False := by
  have H := q292 h (by decide) (by decide)
  simp [q4 h (by decide)] at H

lemma q297 {n : ℕ} (h : Good 25 40 n) : False := by
  have H := q292 h (by decide) (by decide)
  simp [q4 h (by decide)] at H

lemma q298 {n : ℕ} (h : Good 41 64 n) : False := by
  have H := q292 h (by decide) (by decide)
  simp [q4 h (by decide)] at H

lemma q299 {n : ℕ} (h : Good 65 79 n) : False := by
  have H := q292 h (by decide) (by decide)
  simp [q4 h (by decide)] at H

-- A code of 0 or 1 checks l or 2*l+1. Larger codes select x = l+c-1.
-- A factor bound for n+i applies when 2*i ≥ b, so stop before i drops below that.
def q300 (b c : ℕ) : ℕ :=
  if b < 318 then max 1 (c-1 - (b-1)/2) else max 1 (c-1)

def q301 (a b l c : ℕ) : Bool :=
  if c = 0 then b.factorial ^ 18 % l != 0
  else if c = 1 then (2*b-1).factorial ^ 18 % (2*l+1) != 0
  else
    let x := l + (c-1)
    (c-1 ≤ a) && (if b < 318 ∧ b ≤ 2*(c-1) ∧ 2*a+b-2 < x then
      (2*a+b-2).factorial ^ 18 % x != 0
    else Nat.gcd x (min 317 (x-1)).factorial == 1)

def q302 (a b : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, l, _ => l
  | d+1, l, z =>
    let c := z % 128
    if q301 a b l c then q302 a b d (l + q300 b c) (z / 128) else 0

lemma q303 {a b n l c : ℕ} (g : Good a b n) (ha : a ≤ 80)
    (hl : 1 ≤ l) (hle : l ≤ n) (ht : q301 a b l c = true) :
    l + q300 b c ≤ n := by
  by_contra! h
  have hj : q300 b c ≤ max 1 (c-1) := by
    unfold q300
    split <;> omega
  unfold q301 at ht
  split at ht
  · subst c
    have : l = n := by omega
    subst l
    simp [Nat.mod_eq_zero_of_dvd g.base] at ht
  split at ht
  · subst c
    have : l = n := by omega
    subst l
    simp [Nat.mod_eq_zero_of_dvd g.odd] at ht
  dsimp only at ht
  obtain ⟨hc, ht⟩ := Bool.and_eq_true_iff.mp ht
  have hc' := of_decide_eq_true hc
  obtain ⟨hd,hp⟩ := g.run (l+(c-1)-n) (by omega) (by omega)
  rw [show n+(l+(c-1)-n) = l+(c-1) by omega] at hd hp
  split at ht
  · rename_i cond
    rw [q300, if_pos cond.1] at h
    specialize hd (by omega)
    simp [Nat.mod_eq_zero_of_dvd hd] at ht
  · have := g.high
    exact hp (q0 (by omega) (by omega) (eq_of_beq ht))

def q304 (a b l r : ℕ) : Prop := ∀ n, Good a b n → l ≤ n → r ≤ n

lemma q305 (a b d l z r : ℕ) (ha : a ≤ 80) (hl : 1 ≤ l)
    (ht : q302 a b d l z = r) : q304 a b l r := by
  subst r
  intro n g hn
  induction d generalizing l z with
  | zero => exact hn
  | succ d ih =>
    rw [q302]
    split
    · exact ih _ (z / 128) (by omega) (q303 g ha hl hn ‹_›)
    · exact Nat.zero_le _

lemma q306 {a b l m r : ℕ} (f : q304 a b l m) (g : q304 a b m r) :
    q304 a b l r := fun n h hn => g n h (f n h hn)
lemma q307 : q304 80 100000 81 9551 :=
  q305 80 100000 128 81 229502908355071981064559119942936610687864961409496757008219315454146959519594795315221420526156763552450071896526728797052016206260031739302802232921011632229820436591490215551142330353551762675712084888697233377502709174064590250443631977830322972089496165744093980365 9551 (by decide) (by decide) (by decide +kernel)

lemma q308 : q304 80 100000 9551 18869 :=
  q305 80 100000 128 9551 278322675802623786784762693469289645639604524204465357449130818175987800190679854059345230610685845912688819421597064823777133623081951975771850379315169708745387160110427748805841675199822974685990164683790460427809815332073192923285068488848638779189841494609593786833 18869 (by decide) (by decide) (by decide +kernel)

lemma q309 : q304 80 100000 18869 28279 :=
  q305 80 100000 128 18869 328618099502510463293581393642894194438908946892106334403480317357719400207892059788079536630983280004962026488733402999954899335221441885840346646410209548291640144462537169761438248184154073581769639836396663070655660769012067649641894606375362410599064726928832520655 28279 (by decide) (by decide) (by decide +kernel)

lemma q310 : q304 80 100000 28279 37657 :=
  q305 80 100000 128 28279 328624133577034911659222192935203152600429461720648293171245488779754812704402830434442714335950820005036289986729772703502733835907422365910174021428363463873939732997153862540716945387930921371853574255169536478778694007572005783106169055211122845572973756374479661001 37657 (by decide) (by decide) (by decide +kernel)

lemma q311 : q304 80 100000 37657 46643 :=
  q305 80 100000 128 37657 320369547211184511780516409052528298927412457618311402925590539882658857326053356613138414786007035176014731327210563416939975400282847822142589241442437213689338179006831821515529886162986247329863244689533901757017631790680187645379950532446653815075169710935874199997 46643 (by decide) (by decide) (by decide +kernel)

lemma q312 : q304 80 100000 46643 55997 :=
  q305 80 100000 128 46643 320370035287207346816016786000255356389171544648939770033743842413708945500542010885822592774570315752550064469864730066734404276111934810598056793812811871064885501454503059537669819922553153646422298212890566496548985293279689991264566928014406364157413329439206365393 55997 (by decide) (by decide) (by decide +kernel)

lemma q313 : q304 80 100000 55997 65111 :=
  q305 80 100000 128 55997 328172725618609189259339629696986604497782044505013372108170527669394577294397709865857611341130889289500890785254407263699883389474943591575201230213954009749348308605924615673303032291748095359639343313471221008244902451174794470475527839167198078791422671255334283193 65111 (by decide) (by decide) (by decide +kernel)

lemma q314 : q304 80 100000 65111 74441 :=
  q305 80 100000 128 65111 328559668115371460493759776426069148998426247426679968456557098812115220897685261518257416195758378373696162329329374520195301652746679214807660932895061037982360680721077482404194348993601192717157826037370617379175340256164326610428964281271582496568832787991126730185 74441 (by decide) (by decide) (by decide +kernel)

lemma q315 : q304 80 100000 74441 83497 :=
  q305 80 100000 128 74441 336811727289379009519705357144803840485815470029231057588915868919809854288759478888589193803627411913335126769258699505415776617132329022847719970835612348676111381913208355721608721281076680094249283238276202654993511889793613780630141034807297252752924934726638003921 83497 (by decide) (by decide) (by decide +kernel)

lemma q316 : q304 80 100000 83497 92809 :=
  q305 80 100000 128 83497 303924327817499379148396936333410376874921286237866388814361322561509066565458923389210719162835996950696735222254189274571449440605720138952249422736372685411343801991792695803344104092338884959631243443893998661959923577374036115197915693774129961781147785142159534019 92809 (by decide) (by decide) (by decide +kernel)

lemma q317 : q304 80 100000 92809 100019 :=
  q305 80 100000 101 92809 313700329048968471429948303264185685921736083752718556872529187563211823155298633390925581492461702620361214281399012685682213872874359441137441536679739845740446391222321924134802361572725728006618987105256170939 100019 (by decide) (by decide) (by decide +kernel)

lemma q318 {n : ℕ} (h : Good 80 100000 n) : False := by
  have hh := (q306 (q306 (q306 q307 q308) (q306 q309 (q306 q310 q311))) (q306 (q306 q312 (q306 q313 q314)) (q306 q315 (q306 q316 q317)))) n h h.low
  have := h.high
  omega


lemma q319 {x b : ℕ} (hx : 0 < x) (hu : x ≤ 2^18)
    (h : ∀ p : ℕ, p.Prime → p ∣ x → p ≤ b) : x ∣ b.factorial ^ 18 := by
  apply (Nat.factorization_le_iff_dvd hx.ne' (pow_ne_zero _ (Nat.factorial_ne_zero _))).mp
  intro p
  by_cases hp : p.Prime
  · by_cases hd : p ∣ x
    · have h1 := (hp.dvd_iff_one_le_factorization (Nat.factorial_ne_zero b)).mp
        (Nat.dvd_factorial hp.pos (h p hp hd))
      have h2 : x.factorization p ≤ 18 :=
        Nat.factorization_le_of_le_pow (hu.trans (Nat.pow_le_pow_left hp.two_le _))
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      omega
    · rw [Nat.factorization_eq_zero_of_not_dvd hd]
      exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime x hp]
    exact Nat.zero_le _

end OMA.AuxStep

open Finset OMA.AuxStep

theorem OMA.solution : OMA.R_Erdos931_erdos_931_variants_exists_prime_R3_H1_R1.H2 := by
  intro k t n m ht htk hk hn gap bound sm _ far hits same
  change 2*n < m+t at far
  have back (x : ℕ) (lo : m < x) (hi : x ≤ m+t) (p : ℕ) (hp : p.Prime)
      (hd : p ∣ x) : ∃ i ∈ Icc 1 k, p ∣ n+i := by
    have mem : p ∈ (∏ j ∈ Icc 1 t, (m+j)).primeFactors := by
      refine Nat.mem_primeFactors.mpr ⟨hp, ?_, ?_⟩
      · apply dvd_trans hd
        have h := dvd_prod_of_mem (fun j => m+j)
          (show x-m ∈ Icc 1 t from mem_Icc.mpr ⟨by omega, by omega⟩)
        rwa [show m+(x-m) = x by omega] at h
      · exact prod_ne_zero_iff.mpr fun j _ => by omega
    rw [← same] at mem
    exact (Prime.dvd_finsetProd_iff hp.prime _).mp (Nat.dvd_of_mem_primeFactors mem)
  have make (a b : ℕ) (ha : a ≤ k) (hb : k ≤ b) : Good a b n := by
    refine ⟨by omega, hn, q319 (by omega) (by omega) ?_,
      q319 (by omega) (by omega) ?_, ?_⟩
    · intro p hp hd
      obtain ⟨i,hi,di⟩ := back (2*n) bound (by omega) p hp (dvd_mul_of_dvd_right hd _)
      have := mem_Icc.mp hi
      have h := Nat.le_of_dvd (by omega : 0 < i) ((Nat.dvd_add_iff_right hd).mpr di)
      omega
    · intro p hp hd
      obtain ⟨i,hi,di⟩ := back (2*n+1) (by omega) far p hp hd
      have := mem_Icc.mp hi
      have h := Nat.le_of_dvd (by omega : 0 < 2*(n+i)-(2*n+1))
        (Nat.dvd_sub (dvd_mul_of_dvd_right di 2) hd)
      omega
    · intro i hi hia
      have mem : i ∈ Icc 1 k := mem_Icc.mpr ⟨hi, by omega⟩
      constructor
      · intro hbi
        apply q319 (by omega) (by omega)
        intro p hp hd
        obtain ⟨j,hj,dj,_⟩ := hits i mem p hp hd
        have := mem_Icc.mp hj
        have dm := (Nat.dvd_sub_iff_left (by omega : n+i ≤ m+j) hd).mp dj
        have h := Nat.le_of_dvd (by omega : 0 < 2*(n+i)-(m+j))
          (Nat.dvd_sub (dvd_mul_of_dvd_right hd 2) dm)
        omega
      · intro hp
        have := sm i mem (n+i) hp (dvd_refl _)
        omega
  by_cases h4 : k ≤ 4
  · exact q293 (make 3 4 (by omega) h4)
  by_cases h8 : k ≤ 8
  · exact q294 (make 5 8 (by omega) h8)
  by_cases h14 : k ≤ 14
  · exact q295 (make 9 14 (by omega) h14)
  by_cases h24 : k ≤ 24
  · exact q296 (make 15 24 (by omega) h24)
  by_cases h40 : k ≤ 40
  · exact q297 (make 25 40 (by omega) h40)
  by_cases h64 : k ≤ 64
  · exact q298 (make 41 64 (by omega) h64)
  by_cases h79 : k ≤ 79
  · exact q299 (make 65 79 (by omega) h79)
  exact q318 (make 80 100000 (by omega) (by omega))
