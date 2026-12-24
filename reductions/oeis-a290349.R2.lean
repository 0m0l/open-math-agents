import OMAStatements.S_oeis_a290349

-- Credit: @qtyan0721
-- Developed with OpenAI assistance. See the R1 reduction by @kaitsbox37-pixel.
-- The essential change is that the 7 class and the 14 mod 16 subclass are both
-- unnecessary. Four multipliers translate the two retained types into a partition
-- of the eight square classes over the 2-adics. No BSD theorem is invoked here.

namespace OMA.R_oeis_a290349_R2
open OMA.S_oeis_a290349

def H1 : Prop := ∀ d : ℕ, Squarefree d → d % 8 = 5 → IsCongruent d

def H2 : Prop := ∀ d : ℕ, Squarefree d → d % 16 = 6 → IsCongruent d

lemma enlarge {m b : ℕ} (hb : 0 < b) (hm : IsCongruent m) :
    IsCongruent (b^2*m) := by
  obtain ⟨hp,x,y,z,hx,hy,hs,ha⟩ := hm
  have hr : (0 : ℚ) < b := by exact_mod_cast hb
  refine ⟨by positivity, b*x, b*y, b*z, by positivity, by positivity, ?_, ?_⟩
  · rw [mul_pow,mul_pow,mul_pow,← mul_add,hs]
  · push_cast
    rw [← ha]
    ring

lemma shrink {m : ℕ} (h : IsCongruent (4*m)) : IsCongruent m := by
  obtain ⟨hp,x,y,z,hx,hy,hs,ha⟩ := h
  refine ⟨by omega,x/2,y/2,z/2,by positivity,by positivity,?_,?_⟩
  · rw [div_pow,div_pow,div_pow,← add_div,hs]
  · push_cast at ha
    linarith

lemma strip_odd_square (m : ℕ) (h : m%8 = 5 ∨ m%16 = 6) :
    ∃ b d : ℕ, 0 < b ∧ b^2*d = m ∧ Squarefree d ∧ (d%8 = 5 ∨ d%16 = 6) := by
  obtain ⟨d,b,rfl,hs⟩ := Nat.sq_mul_squarefree m
  have hb : b % 2 = 1 := by
    by_contra hh
    obtain ⟨r,hr⟩ : 2 ∣ b := by omega
    have hd : 4 ∣ b^2*d := ⟨r^2*d, by rw [hr]; ring⟩
    omega
  have h8 : b^2 % 8 = 1 := by
    rw [Nat.pow_mod]
    have : b%8=1 ∨ b%8=3 ∨ b%8=5 ∨ b%8=7 := by omega
    rcases this with e | e | e | e <;> rw [e]
  have heq (u : ℕ) : b^2*u % 8 = u % 8 := by rw [Nat.mul_mod,h8,one_mul,Nat.mod_mod]
  refine ⟨b,d,by omega,rfl,hs,?_⟩
  rcases h with h | h
  · exact Or.inl ((heq d).symm.trans h)
  · have h6 : d%8 = 6 := by rw [← heq]; omega
    obtain ⟨u,rfl⟩ : 2 ∣ d := by omega
    rw [show b^2*(2*u) = 2*(b^2*u) by ring] at h
    have hu := heq u
    right
    omega

lemma use_type (h1 : H1) (h2 : H2) (m : ℕ) (h : m%8 = 5 ∨ m%16 = 6) :
    IsCongruent m := by
  obtain ⟨b,d,hb,rfl,hs,hg⟩ := strip_odd_square m h
  exact enlarge hb (hg.elim (h1 d hs) (h2 d hs))

lemma select_multiplier (h1 : H1) (h2 : H2) (s : ℕ) (h : ¬ 4 ∣ s) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5 ∧ IsCongruent (k*s) := by
  have hs : s%8=1 ∨ s%8=3 ∨ s%8=5 ∨ s%8=7 ∨
      s%16=2 ∨ s%16=6 ∨ s%16=10 ∨ s%16=14 := by omega
  rcases hs with e | e | e | e | e | e | e | e
  · exact ⟨5,by decide,by decide,use_type h1 h2 _ (by omega)⟩
  · exact ⟨2,by decide,by decide,use_type h1 h2 _ (by omega)⟩
  · exact ⟨1,by decide,by decide,use_type h1 h2 _ (by omega)⟩
  · exact ⟨3,by decide,by decide,use_type h1 h2 _ (by omega)⟩
  · exact ⟨3,by decide,by decide,use_type h1 h2 _ (by omega)⟩
  · exact ⟨1,by decide,by decide,use_type h1 h2 _ (by omega)⟩
  · obtain ⟨u,rfl⟩ : 2 ∣ s := by omega
    have hu := use_type h1 h2 u (by omega)
    exact ⟨2,by decide,by decide,by rw [← mul_assoc]; exact enlarge (b:=2) (by decide) hu⟩
  · exact ⟨5,by decide,by decide,use_type h1 h2 _ (by omega)⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a290349.main := by
  intro h1 h2 n hn
  obtain ⟨s,b,hsb,hs⟩ := Nat.sq_mul_squarefree n
  have hb : 0 < b := by
    by_contra! he
    have hz : b = 0 := by omega
    simp [hz] at hsb
    omega
  have hf : ¬ 4 ∣ s := fun h => (by
    have := Nat.isUnit_iff.mp (hs 2 h)
    omega)
  obtain ⟨k,hk,h5,hc⟩ := select_multiplier h1 h2 s hf
  have hkn : IsCongruent (k*n) := by
    rw [show k*n = b^2*(k*s) by rw [← hsb]; ring]
    exact enlarge hb hc
  have hmem : k ∈ {j : ℕ | 1 ≤ j ∧ IsCongruent (j*n)} := ⟨hk,hkn⟩
  have hle : a n ≤ k := Nat.sInf_le hmem
  obtain ⟨ha,ht⟩ : a n ∈ {j : ℕ | 1 ≤ j ∧ IsCongruent (j*n)} := Nat.sInf_mem ⟨k,hmem⟩
  have hne : a n ≠ 4 := by
    intro h4
    rw [h4] at ht
    have hm : 1 ∈ {j : ℕ | 1 ≤ j ∧ IsCongruent (j*n)} :=
      ⟨le_rfl, by rw [one_mul]; exact shrink ht⟩
    have : a n ≤ 1 := Nat.sInf_le hm
    omega
  simp only [Finset.mem_insert,Finset.mem_singleton]
  omega

end OMA.R_oeis_a290349_R2
