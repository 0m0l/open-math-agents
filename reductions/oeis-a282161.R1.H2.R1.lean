import OMAReductions.R_oeis_a282161_R1

/-!
# Descent by 16 and ternary representations for A282161
Credit: @Oceanswave

Scaling a quadruple by four multiplies its sum by sixteen, preserves the
two square conditions and is injective. At a primitive index any expression
as three squares with unequal first two entries and positive last entry
already gives two solutions, by taking x = 0 and exchanging y and z.
The only ternary expressions for which all these exchanges fail are the
axis and diagonal types. Both types give positivity without any hypothesis.
-/
namespace OMA.R_oeis_a282161_R1_H2_R1
open OMA.S_oeis_a282161

/-- Primitive numbers with no ternary representation. By the three-square
theorem these are precisely the primitive numbers of shape 4^j(8k+7). -/
def H1 : Prop := ∀ n : ℕ, 0 < n → ¬16 ∣ n →
  (¬ ∃ r s t : ℕ, r^2+s^2+t^2=n) →
  0 < a n ∧ (n ∉ ({1,23,28,79,119,191,223,263,463,703,860,1052} : Finset ℕ) → 1 < a n)

/-- Multiplicity at primitive squares and three times squares. -/
def H2 : Prop := ∀ n t : ℕ, 0 < n → ¬16 ∣ n → (n=t^2 ∨ n=3*t^2) →
  n ∉ ({1,23,28,79,119,191,223,263,463,703,860,1052} : Finset ℕ) → 1 < a n

lemma finite_witnesses (n : ℕ) :
    {v : ℕ × ℕ × ℕ × ℕ | P n v.1 v.2.1 v.2.2.1 v.2.2.2}.Finite := by
  apply (Set.finite_Iic ((n,n,n,n) : ℕ × ℕ × ℕ × ℕ)).subset
  rintro ⟨x,y,z,w⟩ ⟨_,_,_,he⟩
  change x ≤ n ∧ y ≤ n ∧ z ≤ n ∧ w ≤ n
  dsimp at he
  have bound (a : ℕ) : a ≤ a^2 := Nat.le_self_pow (by decide) _
  exact ⟨(bound x).trans (by omega),(bound y).trans (by omega),
    (bound z).trans (by omega),(bound w).trans (by omega)⟩

lemma scale_count (n : ℕ) : a n ≤ a (16*n) := by
  let scale (v : ℕ × ℕ × ℕ × ℕ) := (4*v.1,4*v.2.1,4*v.2.2.1,4*v.2.2.2)
  apply Set.ncard_le_ncard_of_injOn scale _ _ (finite_witnesses _)
  · rintro ⟨x,y,z,w⟩ ⟨hw,⟨r,hr⟩,⟨q,hq⟩,hs⟩
    change P (16*n) (4*x) (4*y) (4*z) (4*w)
    dsimp at hw hr hq hs
    refine ⟨by omega,⟨2*r,by rw [hr]; ring⟩,⟨4*q,?_⟩,?_⟩
    · push_cast
      linear_combination 16*hq
    · rw [← hs]
      ring
  · rintro ⟨x,y,z,w⟩ _ ⟨x',y',z',w'⟩ _ he
    simpa [scale] using he

lemma ternary {n r s t : ℕ} (ht : 0 < t) (hs : r^2+s^2+t^2=n) :
    P n 0 r s t := by
  refine ⟨ht,⟨0,by simp⟩,⟨5*(r:ℤ)-10*(s:ℤ),by norm_num [pow_two]⟩,?_⟩
  simpa using hs

lemma ternary_counts {n r s t : ℕ} (ht : 0 < t) (hs : r^2+s^2+t^2=n) :
    0 < a n ∧ (r ≠ s → 1 < a n) := by
  have first := ternary ht hs
  constructor
  · exact (Set.ncard_pos (finite_witnesses n)).mpr ⟨(0,r,s,t),first⟩
  · intro ne
    have other := ternary (r:=s) (s:=r) ht (by linarith)
    apply (Set.one_lt_ncard (finite_witnesses n)).mpr
    exact ⟨(0,r,s,t),first,(0,s,r,t),other,fun eq => ne (congrArg (fun v : ℕ × ℕ × ℕ × ℕ => v.2.1) eq)⟩

lemma primitive (h₁ : H1) (h₂ : H2) (n : ℕ) (hn : 0 < n) (hd : ¬16 ∣ n) :
    0 < a n ∧ (a n = 1 → n ∈ ({1,23,28,79,119,191,223,263,463,703,860,1052} : Finset ℕ)) := by
  classical
  by_cases tri : ∃ r s t : ℕ, r^2+s^2+t^2=n
  · obtain ⟨r,s,t,hs⟩ := tri
    have hst : s^2+t^2+r^2=n := by linarith
    have htr : t^2+r^2+s^2=n := by linarith
    have pos : 0 < a n := by
      by_cases ht : 0<t
      · exact (ternary_counts ht hs).1
      by_cases hr : 0<r
      · exact (ternary_counts hr hst).1
      have hh : 0<s := by by_contra! h; simp_all
      exact (ternary_counts hh htr).1
    refine ⟨pos,?_⟩
    intro one
    by_contra notSeed
    have eq₁ : 0<t → r=s := fun ht => by by_contra h; have := (ternary_counts ht hs).2 h; omega
    have eq₂ : 0<r → s=t := fun hr => by by_contra h; have := (ternary_counts hr hst).2 h; omega
    have eq₃ : 0<s → t=r := fun hs' => by by_contra h; have := (ternary_counts hs' htr).2 h; omega
    have shape : ∃ u, n=u^2 ∨ n=3*u^2 := by
      by_cases hr : r=0
      · subst r
        by_cases ht : t=0
        · exact ⟨s,Or.inl (by simpa [ht] using hs.symm)⟩
        · have hzero := eq₁ (by omega)
          exact ⟨t,Or.inl (by simpa [← hzero] using hs.symm)⟩
      · have hh := eq₂ (by omega)
        by_cases ht : t=0
        · exact ⟨r,Or.inl (by simpa [hh,ht] using hs.symm)⟩
        · have h := eq₁ (by omega)
          exact ⟨t,Or.inr (by rw [h,hh] at hs; linarith)⟩
    obtain ⟨u,h⟩ := shape
    exact (Nat.ne_of_gt (h₂ n u hn hd h notSeed)) one
  · obtain ⟨pos,mult⟩ := h₁ n hn hd tri
    exact ⟨pos,fun he => by by_contra h; exact (Nat.ne_of_gt (mult h)) he⟩

theorem main : H1 → H2 → OMA.R_oeis_a282161_R1.H2 := by
  intro h₁ h₂
  have all_pos (n : ℕ) : 0<n → 0<a n ∧ (a n=1 →
      ∃ k m : ℕ, m ∈ ({1,23,28,79,119,191,223,263,463,703,860,1052} : Finset ℕ) ∧ n=16^k*m) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases hd : 16 ∣ n
      · obtain ⟨v,rfl⟩ := hd
        obtain ⟨hv,uniq⟩ := ih v (by omega) (by omega)
        have count := scale_count v
        refine ⟨by omega,?_⟩
        intro he
        obtain ⟨k,m,hm,eq⟩ := uniq (by omega)
        exact ⟨k+1,m,hm,by rw [eq,pow_succ]; ring⟩
      · obtain ⟨hp,hu⟩ := primitive h₁ h₂ n hn hd
        exact ⟨hp,fun he => ⟨0,n,hu he,by simp⟩⟩
  intro n hn
  exact all_pos n (by omega)

end OMA.R_oeis_a282161_R1_H2_R1
