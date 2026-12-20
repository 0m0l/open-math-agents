import OMAReductions.R_oeis_a290342_R2

-- Reduction oeis-a290342.R2.H1.R1 of step oeis-a290342.R2.H1
-- Credit: @kumagi

namespace OMA.R_oeis_a290342_R2_H1_R1

/-!
The unconstrained representation follows from Legendre's three-square theorem at
16n+2. The only ways it can fail to give the requested positive triangular shift
and positive remainder are z=0 (n is a binary norm) and x=y=0 (n is triangular).
The first hypothesis is available from the three-square theorem in the project's
proofs/oeis-a004215.lean. The other two concern only those exceptional families.
-/

set_option maxRecDepth 20000 in
private theorem residues : ∀ a b c : Fin 16, a.val%2=1 → b.val%2=0 →
    (a.val^2+(a.val+b.val)^2+c.val^2)%16=2 →
    c.val%4=0 ∧ ((b.val%8=0 ∧ (2*a.val+b.val)%4=2) ∨
    ((2*a.val+b.val)%8=0 ∧ b.val%4=2)) := by decide

private theorem decode {n u d w : ℕ} (h : Odd u ∧ Even d ∧ u^2+(u+d)^2+w^2=16*n+2) :
    ∃ x y z : ℕ, x^2+2*y^2+z*(z+1)/2=n := by
  obtain ⟨hu,hd,he⟩ := h
  have mu := Nat.mod_modEq u 16
  have md := Nat.mod_modEq d 16
  have mw := Nat.mod_modEq w 16
  have hm := ((mu.pow 2).add ((mu.add md).pow 2)).add (mw.pow 2)
  change _ % 16 = (u^2+(u+d)^2+w^2)%16 at hm
  rw [he] at hm
  have hr := residues ⟨u%16,Nat.mod_lt _ (by decide)⟩ ⟨d%16,Nat.mod_lt _ (by decide)⟩
    ⟨w%16,Nat.mod_lt _ (by decide)⟩ (by dsimp; obtain ⟨a,ha⟩ := hu; omega)
    (by dsimp; obtain ⟨a,ha⟩ := hd; omega) (by dsimp; omega)
  dsimp at hr
  obtain ⟨hw,hcases⟩ := hr
  let x := w/4
  have hx : w=4*x := by dsimp [x]; omega
  rcases hcases with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · let y := d/8
    let z := (2*u+d)/4
    have hy : 8*y=d := by dsimp [y]; omega
    have hz : 4*z+2=2*u+d := by dsimp [z]; omega
    refine ⟨x,y,z,?_⟩
    rw [hx] at he
    nlinarith [congrArg (fun a : ℕ => a^2) hy,congrArg (fun a : ℕ => a^2) hz,
      Nat.div_mul_cancel (Nat.two_dvd_mul_add_one z)]
  · let y := (2*u+d)/8
    let z := d/4
    have hy : 8*y=2*u+d := by dsimp [y]; omega
    have hz : 4*z+2=d := by dsimp [z]; omega
    refine ⟨x,y,z,?_⟩
    rw [hx] at he
    nlinarith [congrArg (fun a : ℕ => a^2) hy,congrArg (fun a : ℕ => a^2) hz,
      Nat.div_mul_cancel (Nat.two_dvd_mul_add_one z)]

private theorem unrestricted (hleg : ∀ n : ℕ, ∃ a b c : ℕ, a^2+b^2+c^2=16*n+2) (n : ℕ) :
    ∃ x y z : ℕ, x^2+2*y^2+z*(z+1)/2 = n := by
  obtain ⟨a,b,c,he⟩ := hleg n
  have sorted (i j w : ℕ) (hi : Odd i) (hj : Odd j) (hs : i^2+j^2+w^2=16*n+2) :
      ∃ u d w : ℕ, Odd u ∧ Even d ∧ u^2+(u+d)^2+w^2=16*n+2 := by
    wlog hij : i ≤ j generalizing i j
    · exact this j i hj hi (by linarith) (by omega)
    have hsub : i + (j-i) = j := by omega
    refine ⟨i,j-i,w,hi,?_,by rwa [hsub]⟩
    obtain ⟨i',hi'⟩ := hi
    obtain ⟨j',hj'⟩ := hj
    exact ⟨j'-i',by omega⟩
  have hm := (((Nat.mod_modEq a 4).pow 2).add ((Nat.mod_modEq b 4).pow 2)).add
    ((Nat.mod_modEq c 4).pow 2)
  change _ % 4 = (a^2+b^2+c^2)%4 at hm
  rw [he] at hm
  have par : ∀ a b c : Fin 4, (a.val^2+b.val^2+c.val^2)%4=2 →
      (a.val%2=1 ∧ b.val%2=1) ∨ (a.val%2=1 ∧ c.val%2=1) ∨
      (b.val%2=1 ∧ c.val%2=1) := by decide
  have hp := par ⟨a%4,by omega⟩ ⟨b%4,by omega⟩ ⟨c%4,by omega⟩ (by dsimp; omega)
  dsimp at hp
  have H : ∃ u d w : ℕ, Odd u ∧ Even d ∧ u^2+(u+d)^2+w^2=16*n+2 := by
    rcases hp with h | h | h
    · exact sorted a b c (Nat.odd_iff.mpr (by omega)) (Nat.odd_iff.mpr (by omega)) he
    · exact sorted a c b (Nat.odd_iff.mpr (by omega)) (Nat.odd_iff.mpr (by omega)) (by linarith)
    · exact sorted b c a (Nat.odd_iff.mpr (by omega)) (Nat.odd_iff.mpr (by omega)) (by linarith)
  obtain ⟨u,d,w,hs⟩ := H
  exact decode hs

def H1 : Prop := ∀ n : ℕ, ∃ a b c : ℕ, a^2+b^2+c^2 = 16*n+2

def H2 : Prop := ∀ a b : ℕ, 2 < a^2+2*b^2 → ∃ x y z : ℕ,
    0 < z ∧ 0 < x^2+2*y^2 ∧ x^2+2*y^2+z*(z+1)/2 = a^2+2*b^2

def H3 : Prop := ∀ s : ℕ, 2 < s*(s+1)/2 →
    (¬ ∃ a b : ℕ, s*(s+1)/2 = a^2+2*b^2) → ∃ x y z : ℕ,
    0 < z ∧ 0 < x^2+2*y^2 ∧ x^2+2*y^2+z*(z+1)/2 = s*(s+1)/2

theorem main : H1 → H2 → H3 → OMA.R_oeis_a290342_R2.H1 := by
  intro hleg hnorm htri n hn
  suffices h : ∃ x y z : ℕ, 0 < z ∧ 0 < x^2+2*y^2 ∧ x^2+2*y^2+z*(z+1)/2=n by
    obtain ⟨x,y,z,hz,hm,he⟩ := h
    exact ⟨_,z,hm,hz,he,fun p hp hi => OMA.R_oeis_a290342_R2.even_valuations_of_norm hp hi x y⟩
  by_cases hb : ∃ a b : ℕ, n = a^2+2*b^2
  · obtain ⟨a,b,rfl⟩ := hb
    exact hnorm a b hn
  obtain ⟨x,y,z,he⟩ := unrestricted hleg n
  by_cases hm : x^2+2*y^2 = 0
  · rw [hm,zero_add] at he
    subst n
    exact htri z hn hb
  · refine ⟨x,y,z,?_,Nat.pos_of_ne_zero hm,he⟩
    by_contra! hz
    exact hb ⟨x,y,by simpa [Nat.eq_zero_of_le_zero hz] using he.symm⟩

end OMA.R_oeis_a290342_R2_H1_R1
