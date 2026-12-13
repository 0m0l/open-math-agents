import FormalConjectures.OEIS.«219055»

/-! Normalize both signed gaps using disjoint increasing prime pairs.
A parity-preserving shift of the target recovers the chosen orientations.
-/

namespace PrimePairNormalization

private def magnitude (u : ℤ) : ℕ := 6*u.natAbs

private def upperOffset (u : ℤ) : ℕ :=
  if 0≤u then magnitude u else 0

private theorem offset_le (u : ℤ) : upperOffset u ≤ magnitude u := by
  unfold upperOffset
  split <;> omega

private theorem offset_even (u : ℤ) : upperOffset u % 2 = 0 := by
  unfold upperOffset magnitude
  split <;> omega

private theorem offsets_difference (u : ℤ) :
    (upperOffset u:ℤ)-(magnitude u-upperOffset u:ℕ) = 6*u := by
  by_cases hu : 0≤u
  · simp only [upperOffset,if_pos hu,Nat.sub_self,Nat.cast_zero,sub_zero,magnitude,
      Nat.cast_mul,Nat.cast_ofNat,Int.natAbs_of_nonneg hu]
  · simp [upperOffset,hu,magnitude,Int.ofNat_natAbs_of_nonpos (le_of_not_ge hu)]

private theorem primes_reorient (u : ℤ) (p : ℕ) (hp : p.Prime)
    (hp' : (p+magnitude u).Prime) :
    (p+upperOffset u).Prime ∧ (p+(magnitude u-upperOffset u)).Prime := by
  by_cases hu : 0≤u <;> simp [upperOffset,hu,hp,hp']

/-- The integer tested in the disjoint orientation of the two prime pairs. -/
private def shifted (n : ℕ) (u v : ℤ) : ℕ :=
  n-upperOffset u+(1+n%2)*upperOffset v

theorem shifted_parity (n : ℕ) (u v : ℤ) (hn : upperOffset u≤n) :
    shifted n u v % 2 = n%2 := by
  have hu := offset_even u
  have hv := offset_even v
  rcases (show n%2=0 ∨ n%2=1 by omega) with h | h <;>
    unfold shifted <;> rw [h] <;> omega

/-- Disjoint increasing prime pairs can be turned to either signed orientation. -/
theorem reorient {n p q : ℕ} (u v : ℤ) (hn : upperOffset u≤n)
    (horder : q+magnitude v<p) (hp : p.Prime) (hp' : (p+magnitude u).Prime)
    (hq : q.Prime) (hq' : (q+magnitude v).Prime)
    (hm : shifted n u v = p+(1+shifted n u v % 2)*(q+magnitude v)) :
    ∃ a b a' b' : ℕ, b<a ∧ a.Prime ∧ b.Prime ∧ a'.Prime ∧ b'.Prime ∧
      (a:ℤ)-6*u=a' ∧ (b:ℤ)+6*v=b' ∧ n = a+(1+n%2)*b := by
  obtain ⟨hpa,hpa'⟩ := primes_reorient u p hp hp'
  obtain ⟨hqb',hqb⟩ := primes_reorient v q hq hq'
  have hpu := offsets_difference u
  have hqv := offsets_difference v
  have ho := offset_le v
  refine ⟨p+upperOffset u,q+(magnitude v-upperOffset v),
    p+(magnitude u-upperOffset u),q+upperOffset v,
    by omega,hpa,hqb,hpa',hqb',?_,?_,?_⟩
  · push_cast
    omega
  · push_cast
    omega
  rw [shifted_parity n u v hn] at hm
  unfold shifted at hm
  rcases (show n%2=0 ∨ n%2=1 by omega) with h | h <;>
    rw [h] at hm ⊢ <;> omega

/-- Normalize both gaps at once. This keeps even and odd test inputs in
their own classes and preserves the order of the two chosen primes. -/
theorem from_disjoint
    (h : ∀ A B : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      ∃ p q : ℕ, q+6*B<p ∧ p.Prime ∧ (p+6*A).Prime ∧ q.Prime ∧ (q+6*B).Prime ∧
        n=p+(1+n%2)*(q+6*B)) :
    type_of% @OeisA219055.conjecture_2 := by
  intro d₁ d₂ hd₁ hd₂
  obtain ⟨u,rfl⟩ := hd₁
  obtain ⟨v,rfl⟩ := hd₂
  obtain ⟨N,hN⟩ := h u.natAbs v.natAbs
  refine ⟨N+upperOffset u,fun n hn => ?_⟩
  have hnu : upperOffset u≤n := by omega
  have hn' : N ≤ shifted n u v := by unfold shifted; omega
  obtain ⟨p,q,hord,hp,hp',hq,hq',hm⟩ := hN _ hn'
  exact reorient u v hnu hord hp hp' hq hq' hm

/-- Applying the signed conjecture to two nonpositive shifts gives exactly
the disjoint orientation, so the normalization is reversible. -/
theorem to_disjoint (h : type_of% @OeisA219055.conjecture_2) :
    ∀ A B : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      ∃ p q : ℕ, q+6*B<p ∧ p.Prime ∧ (p+6*A).Prime ∧ q.Prime ∧ (q+6*B).Prime ∧
        n=p+(1+n%2)*(q+6*B) := by
  intro A B
  obtain ⟨N,hN⟩ := h (-6*(A:ℤ)) (-6*(B:ℤ)) ⟨-(A:ℤ),by ring⟩ ⟨-(B:ℤ),by ring⟩
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨p,q,p',q',hord,hp,hq,hp',hq',hgapP,hgapQ,hsum⟩ := hN n hn
  have heP : p'=p+6*A := by omega
  have heQ : q=q'+6*B := by omega
  refine ⟨p,q',?_,hp,?_,hq',?_,?_⟩
  · rw [← heQ]; exact hord
  · rw [← heP]; exact hp'
  · rw [← heQ]; exact hq
  · rw [← heQ]; exact hsum


end PrimePairNormalization

namespace OMA.R_OeisA219055_conjecture_2_R2

/-- Even inputs with two disjoint increasing prime pairs. -/
def H1 : Prop :=
  ∀ A B : ℕ, ∃ N : ℕ, ∀ n ≥ N, n%2=0 →
      ∃ p q : ℕ, q+6*B<p ∧ p.Prime ∧ (p+6*A).Prime ∧ q.Prime ∧
        (q+6*B).Prime ∧ n=p+(q+6*B)

/-- Odd inputs with two disjoint increasing prime pairs. -/
def H2 : Prop :=
  ∀ A B : ℕ, ∃ N : ℕ, ∀ n ≥ N, n%2=1 →
      ∃ p q : ℕ, q+6*B<p ∧ p.Prime ∧ (p+6*A).Prime ∧ q.Prime ∧
        (q+6*B).Prime ∧ n=p+2*(q+6*B)

theorem main : H1 → H2 → type_of% @OeisA219055.conjecture_2 := by
  intro he ho
  apply PrimePairNormalization.from_disjoint
  intro A B
  obtain ⟨Ne,hNe⟩ := he A B
  obtain ⟨No,hNo⟩ := ho A B
  refine ⟨max Ne No,fun n hn => ?_⟩
  rcases (show n%2=0 ∨ n%2=1 by omega) with h | h
  · simpa [h] using hNe n ((le_max_left _ _).trans hn) h
  · simpa [h] using hNo n ((le_max_right _ _).trans hn) h


end OMA.R_OeisA219055_conjecture_2_R2
