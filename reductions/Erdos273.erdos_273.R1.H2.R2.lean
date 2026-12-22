import OMAReductions.R_Erdos273_erdos_273_R1

/-!
# Flexible quotient palettes for Erdős 273

Credit: @DMasterGeneral.
The parity observation appears in the prior public paper source (immutable):
https://api.github.com/repositories/1296951331/contents/PAPER_273.tex?ref=9d81d4ba5dea78fa66a2fb8ae21212fe5a8a7760
Earlier public half-cover construction: https://github.com/lefttosolve2/open-math-agents/pull/140695.
The known nine-prime construction appears in EP273.md, lines 23–26
(our offsets are affinely equivalent on period 144):
https://api.github.com/repositories/1462324752/contents/notes/EP273.md?ref=22395e61b42b8b4b62add273a9034306e2cd9d71
Reproduced from the corresponding public first-gap method (read as source):
https://api.github.com/repositories/1462324752/contents/search/ep273/class_cover.py?ref=22395e61b42b8b4b62add273a9034306e2cd9d71
The second palette is from our local exact avoid-six-7560 half-cover,
which leaves half-modulus 6 (prime 13) available for the opposite side.

Reserve prime 5 for the progression 1 modulo 4. Any of three explicit
finite physical-prime palettes can cover the residual 3 modulo 4 in
the quotient coordinate. The third is obtained from the second by swapping
prime 7 for prime 13, both of which give quotient modulus 3. This leaves
a single disjoint hard-half problem.
The hard-half offsets and its finite set may vary freely, and it may choose
which of the three reserved palettes to avoid. The first has nine labels;
the second leaves prime 13 (half-modulus 6) available, and the third leaves
prime 7 (half-modulus 3) available for the hard side. We do not require a uniform
construction avoiding arbitrary finite sets. This is a sufficient reduction,
not a proved equivalence or a novel claim about the usual parity split.
-/

namespace OMA.R_Erdos273_erdos_273_R1_H2_R2

/-- Lifting a quotient residue into the progression 3 modulo 4. -/
private theorem lift_quarter (d t r : ℕ)
    (h : t ≡ r [MOD d / Nat.gcd 4 d]) :
    4*t+3 ≡ 4*r+3 [MOD d] := by
  let g := Nat.gcd 4 d
  have hdvg : g ∣ d := Nat.gcd_dvd_right 4 d
  have h4vg : g ∣ 4 := Nat.gcd_dvd_left 4 d
  obtain ⟨k,hk⟩ := h4vg
  have dv : d ∣ 4*(d/g) := ⟨k, calc
    4*(d/g) = (g*k)*(d/g) := congrArg (fun v : ℕ => v*(d/g)) hk
    _ = (g*(d/g))*k := by ring
    _ = d*k := by rw [Nat.mul_div_cancel' hdvg]⟩
  exact ((h.mul_left' 4).of_dvd dv).add_right 3

/-- The fourth-progression quotient modulus is 3 for both 7 and 13.
One may exchange 7 for 13 in a quotient cover when 13 was unused. -/
private theorem swap_seven_for_thirteen (Q : Finset ℕ)
    (h13 : 13∉Q)
    (prime : ∀ p∈Q, p.Prime ∧ 7≤p)
    (b : ℕ → ℕ)
    (cov : ∀ t : ℕ, ∃ p∈Q,
      t ≡ b p [MOD ((p-1)/Nat.gcd 4 (p-1))]) :
    (∀ p∈insert 13 (Q.erase 7), p.Prime ∧ 7≤p) ∧
    ∃ c : ℕ → ℕ, ∀ t : ℕ, ∃ p∈insert 13 (Q.erase 7),
      t ≡ c p [MOD ((p-1)/Nat.gcd 4 (p-1))] := by
  let c (p : ℕ) := if p=13 then b 7 else b p
  refine ⟨?_,c,?_⟩
  · intro p hp
    simp only [Finset.mem_insert,Finset.mem_erase] at hp
    rcases hp with rfl | ⟨_,hp⟩
    · norm_num
    · exact prime p hp
  · intro t
    obtain ⟨p,hp,hit⟩ := cov t
    by_cases hp7 : p=7
    · subst p
      refine ⟨13, Finset.mem_insert_self _ _,?_⟩
      change t ≡ b 7 [MOD 3]
      exact hit
    · have hp13 : p≠13 := by
        intro eq
        subst p
        exact h13 hp
      refine ⟨p,Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hp7,hp⟩),?_⟩
      simpa only [c, if_neg hp13] using hit

/-- A complete hard half avoiding one of the compact residual palettes.
All of its own labels, its period and its offsets may vary. -/
def H1 : Prop :=
  ∃ (Q s : Finset ℕ) (a : ℕ → ℕ),
    (Q = {7,13,17,19,37,73,97,193,577} ∨
      Q = {7,11,17,19,29,31,37,41,43,61,71,73,109,113,127,181,211,241,271,281,337,379,421,433,541,631,757,1009,2161,2521,7561,15121} ∨
      Q = insert 13 (({7,11,17,19,29,31,37,41,43,61,71,73,109,113,127,181,211,241,271,281,337,379,421,433,541,631,757,1009,2161,2521,7561,15121} : Finset ℕ).erase 7)) ∧
    (∀ d ∈ s, 3 ≤ d ∧ (2*d+1).Prime ∧ 2*d+1 ∉ Q) ∧
    ∀ n : ℕ, ∃ d ∈ s, n ≡ a d [MOD d]

/-- Both literal finite palettes cover the residual after dividing out
the fourth progression. Distinct physical primes may share a quotient
modulus, so the offset function is indexed by the physical prime. -/
def H2 : Prop :=
  ∀ Q : Finset ℕ,
    (Q = {7,13,17,19,37,73,97,193,577} ∨
      Q = {7,11,17,19,29,31,37,41,43,61,71,73,109,113,127,181,211,241,271,281,337,379,421,433,541,631,757,1009,2161,2521,7561,15121}) →
    (∀ p ∈ Q, p.Prime ∧ 7 ≤ p) ∧
    ∃ b : ℕ → ℕ, ∀ t : ℕ, ∃ p ∈ Q,
      t ≡ b p [MOD ((p-1)/Nat.gcd 4 (p-1))]

theorem main : H1 → H2 → OMA.R_Erdos273_erdos_273_R1.H2 := by
  classical
  intro h1 h2
  obtain ⟨Q,s,a,hPalette,hs,ha⟩ := h1
  have palette_cover : (∀ p∈Q, p.Prime ∧ 7≤p) ∧
      ∃ b : ℕ → ℕ, ∀ t : ℕ, ∃ p∈Q,
        t ≡ b p [MOD ((p-1)/Nat.gcd 4 (p-1))] := by
    rcases hPalette with h | h | h
    · exact h2 Q (Or.inl h)
    · exact h2 Q (Or.inr h)
    · rw [h]
      obtain ⟨prime,b,cov⟩ := h2 ({7,11,17,19,29,31,37,41,43,61,71,73,109,113,127,181,211,241,271,281,337,379,421,433,541,631,757,1009,2161,2521,7561,15121} : Finset ℕ) (Or.inr rfl)
      exact swap_seven_for_thirteen _ (by decide) prime b cov
  obtain ⟨hq,b,hb⟩ := palette_cover
  let P : Finset ℕ := insert 5 (s.image fun d => 2*d+1)
  let c (p : ℕ) : ℕ :=
    if p=5 then 1 else if p∈Q then 4*b p+3 else 2*a ((p-1)/2)
  have h5 : 5∈P := by simp [P]
  refine ⟨P∪Q,c,⟨5,Finset.mem_union_left _ h5⟩,?_,?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · rcases Finset.mem_insert.mp h with h | h
      · subst p
        decide
      · obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp h
        exact ⟨(hs d hd).2.1, by have := (hs d hd).1; omega⟩
    · exact ⟨(hq p h).1, by have := (hq p h).2; omega⟩
  · intro n _
    by_cases he : n%2=0
    · obtain ⟨d,hd,hit⟩ := ha (n/2)
      have hpQ : 2*d+1 ∉ Q := (hs d hd).2.2
      have hp5 : 2*d+1 ≠ 5 := by have := (hs d hd).1; omega
      have hh : 2*d/2=d := by omega
      refine ⟨2*d+1,Finset.mem_union_left _ (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨d,hd,rfl⟩)),?_⟩
      change n ≡ c (2*d+1) [MOD (2*d+1-1)]
      simp only [Nat.add_sub_cancel,c,if_neg hp5,if_neg hpQ,hh]
      exact (show 2*(n/2)=n by omega) ▸ hit.mul_left' 2
    · by_cases h1 : n%4=1
      · exact ⟨5,Finset.mem_union_left _ h5,by simpa [c] using h1⟩
      · have h3 : n%4=3 := by omega
        obtain ⟨p,hp,hit⟩ := hb (n/4)
        have hp5 : p≠5 := by have := (hq p hp).2; omega
        have shape : 4*(n/4)+3=n := by omega
        refine ⟨p,Finset.mem_union_right _ hp,?_⟩
        change n ≡ c p [MOD (p-1)]
        simp only [c,if_neg hp5,if_pos hp]
        exact shape ▸ lift_quarter (p-1) (n/4) (b p) hit

end OMA.R_Erdos273_erdos_273_R1_H2_R2
