import OMAReductions.R_oeis_a290472_R2

-- Reduction oeis-a290472.R2.H3.R1 of step oeis-a290472.R2.H3
-- Credit: @bravehon8690

namespace OMA.R_oeis_a290472_R2_H3_R1

/-!
Strip square factors first. For multiples of 5 the diagonalization
2(a+3b)^2+3(a-2b)^2 = 5(a^2+6b^2) permits a sign choice.
For the other squarefree arguments we prove a counting obstruction.
If no desired representation exists, the signed representations of
5N by (1,1,6) lie in two images from (1,1,30) and four images from
the binary form (2,5), all at N. The latter images account for y = 0.
-/

theorem pair_bound {α β : Type} (S : Set α) (f g : α → β) :
    (f '' S ∪ g '' S).encard ≤ 2 * S.encard := by
  rw [two_mul]
  exact (Set.encard_union_le _ _).trans
    (add_le_add (Set.encard_image_le _ _) (Set.encard_image_le _ _))

theorem mod_five (a b c N : ℤ) (he : a^2 + b^2 + 6*c^2 = 5*N) :
    (5 ∣ c ∧ (5 ∣ a - 2*b ∨ 5 ∣ a + 2*b)) ∨
    (5 ∣ b ∧ (5 ∣ a - 2*c ∨ 5 ∣ a + 2*c)) ∨
    (5 ∣ a ∧ (5 ∣ b - 2*c ∨ 5 ∣ b + 2*c)) := by
  have h : ∀ x y z : ZMod 5, x^2+y^2+6*z^2 = 0 →
      (z = 0 ∧ (x - 2*y = 0 ∨ x + 2*y = 0)) ∨
      (y = 0 ∧ (x - 2*z = 0 ∨ x + 2*z = 0)) ∨
      (x = 0 ∧ (y - 2*z = 0 ∨ y + 2*z = 0)) := by decide
  have hh : (a : ZMod 5)^2 + (b : ZMod 5)^2 + 6*(c : ZMod 5)^2 = 0 := by
    have hc := congrArg (fun t : ℤ => (t : ZMod 5)) he
    push_cast at hc
    simpa [show (5 : ZMod 5) = 0 by decide] using hc
  have hc := h a b c hh
  have dv (x : ℤ) : 5 ∣ x ↔ (x : ZMod 5) = 0 := by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd x 5).symm
  simp only [dv]
  push_cast
  exact hc

theorem inverse_pair {a b c N : ℤ} (h : a^2+b^2+6*c^2=5*N)
    (hc : 5 ∣ c) (hb : 5 ∣ a-2*b) :
    ∃ u v w : ℤ, u^2+v^2+30*w^2=N ∧ 2*u+v=a ∧ u-2*v=b ∧ 5*w=c := by
  obtain ⟨w,hw⟩ := hc
  obtain ⟨v,hv⟩ := hb
  have ha : a = 2*(b+2*v)+v := by omega
  refine ⟨b+2*v,v,w,?_,ha.symm,by ring,hw.symm⟩
  rw [ha,hw] at h
  linarith

theorem inverse_mixed {a b c N : ℤ} (h : a^2+b^2+6*c^2=5*N)
    (hb : 5 ∣ b) (ha : 5 ∣ a-2*c)
    (bad : ¬ ∃ x y z : ℤ, y ≠ 0 ∧ 2*x^2+3*y^2+5*z^2=N) :
    ∃ u v : ℤ, 2*u^2+5*v^2=N ∧ 2*u=a ∧ 5*v=b ∧ u=c := by
  obtain ⟨v,hv⟩ := hb
  obtain ⟨y,hy⟩ := ha
  have ha' : a = 2*c+5*y := by omega
  rw [ha',hv] at h
  have eq : 2*(c+y)^2+3*y^2+5*v^2=N := by linarith
  have hy0 : y = 0 := Classical.byContradiction fun hn => bad ⟨c+y,y,v,hn,eq⟩
  subst y
  exact ⟨c,v,by simpa using eq,by omega,hv.symm,rfl⟩

theorem count_obstruction (N : ℤ)
    (bad : ¬ ∃ x y z : ℤ, y ≠ 0 ∧ 2*x^2+3*y^2+5*z^2=N) :
    {r : ℤ × ℤ × ℤ | r.1^2+r.2.1^2+6*r.2.2^2=5*N}.encard ≤
      2 * {r : ℤ × ℤ × ℤ | r.1^2+r.2.1^2+30*r.2.2^2=N}.encard +
      4 * {r : ℤ × ℤ | 2*r.1^2+5*r.2^2=N}.encard := by
  let A := {r : ℤ × ℤ × ℤ | r.1^2+r.2.1^2+30*r.2.2^2=N}
  let B := {r : ℤ × ℤ | 2*r.1^2+5*r.2^2=N}
  let f (r : ℤ × ℤ × ℤ) := (2*r.1+r.2.1,r.1-2*r.2.1,5*r.2.2)
  let g (r : ℤ × ℤ × ℤ) := (2*r.1+r.2.1,2*r.2.1-r.1,5*r.2.2)
  let h (r : ℤ × ℤ) := (2*r.1,5*r.2,r.1)
  let j (r : ℤ × ℤ) := (2*r.1,5*r.2,-r.1)
  let k (r : ℤ × ℤ) := (5*r.2,2*r.1,r.1)
  let l (r : ℤ × ℤ) := (5*r.2,2*r.1,-r.1)
  let T := f '' A ∪ g '' A
  let U := h '' B ∪ j '' B
  let V := k '' B ∪ l '' B
  have cover : {r : ℤ × ℤ × ℤ | r.1^2+r.2.1^2+6*r.2.2^2=5*N} ⊆ T ∪ (U ∪ V) := by
    rintro ⟨a,b,c⟩ (he : a^2+b^2+6*c^2=5*N)
    rcases mod_five a b c N he with ⟨hc,hm|hp⟩|⟨hb,hm|hp⟩|⟨ha,hm|hp⟩
    · obtain ⟨u,v,w,e,e1,e2,e3⟩ := inverse_pair he hc hm
      exact Or.inl (Or.inl ⟨(u,v,w),e,Prod.ext e1 (Prod.ext e2 e3)⟩)
    · have he' : a^2+(-b)^2+6*c^2=5*N := by simpa using he
      obtain ⟨u,v,w,e,e1,e2,e3⟩ := inverse_pair he' hc (by simpa using hp)
      exact Or.inl (Or.inr ⟨(u,v,w),e,Prod.ext e1 (Prod.ext (show 2*v-u=b by omega) e3)⟩)
    · obtain ⟨u,v,e,e1,e2,e3⟩ := inverse_mixed he hb hm bad
      exact Or.inr (Or.inl (Or.inl ⟨(u,v),e,Prod.ext e1 (Prod.ext e2 e3)⟩))
    · have he' : a^2+b^2+6*(-c)^2=5*N := by simpa using he
      obtain ⟨u,v,e,e1,e2,e3⟩ := inverse_mixed he' hb (by simpa using hp) bad
      exact Or.inr (Or.inl (Or.inr ⟨(u,v),e,Prod.ext e1 (Prod.ext e2 (show -u=c by omega))⟩))
    · have he' : b^2+a^2+6*c^2=5*N := by linarith
      obtain ⟨u,v,e,e1,e2,e3⟩ := inverse_mixed he' ha hm bad
      exact Or.inr (Or.inr (Or.inl ⟨(u,v),e,Prod.ext e2 (Prod.ext e1 e3)⟩))
    · have he' : b^2+a^2+6*(-c)^2=5*N := by linarith
      obtain ⟨u,v,e,e1,e2,e3⟩ := inverse_mixed he' ha (by simpa using hp) bad
      exact Or.inr (Or.inr (Or.inr ⟨(u,v),e,Prod.ext e2 (Prod.ext e1 (show -u=c by omega))⟩))
  have hUV : (U ∪ V).encard ≤ 4 * B.encard := by
    rw [show (4 : ℕ∞) = 2+2 by norm_num, add_mul]
    exact (Set.encard_union_le U V).trans (add_le_add (pair_bound B h j) (pair_bound B k l))
  exact (Set.encard_le_encard cover).trans
    ((Set.encard_union_le T _).trans (add_le_add (pair_bound A f g) hUV))

theorem lift_five (a b c : ℤ) (hp : 0 < a^2+b^2+6*c^2) :
    ∃ x y z : ℤ, y ≠ 0 ∧ 2*x^2+3*y^2+5*z^2=5*(a^2+b^2+6*c^2) := by
  by_cases h : a-2*c = 0
  · by_cases e : a+2*c = 0
    · have ha : a = 0 := by omega
      have hc : c = 0 := by omega
      subst a c
      exact ⟨b,b,0,fun hb => by simp [hb] at hp,by ring⟩
    exact ⟨a-3*c,a+2*c,b,e,by ring⟩
  exact ⟨a+3*c,a-2*c,b,h,by ring⟩

def H1 : Prop := ∀ m : ℕ, Squarefree m → m % 6 = 1 →
  ∃ a b c : ℤ, a^2+b^2+6*c^2=m

def H2 : Prop := ∀ m : ℕ, Squarefree m → m % 6 = 5 → ¬ 5 ∣ m →
  2 * {r : ℤ × ℤ × ℤ | r.1^2+r.2.1^2+30*r.2.2^2=(m:ℤ)}.encard +
  4 * {r : ℤ × ℤ | 2*r.1^2+5*r.2^2=(m:ℤ)}.encard <
  {r : ℤ × ℤ × ℤ | r.1^2+r.2.1^2+6*r.2.2^2=5*(m:ℤ)}.encard

theorem main : H1 → H2 → OMA.R_oeis_a290472_R2.H3 := by
  intro reg count n
  obtain ⟨m,d,he,hs⟩ := Nat.sq_mul_squarefree (6*n+5)
  have hd : 0 < d := Nat.pos_of_ne_zero (by intro h; simp [h] at he)
  have hm : m % 6 = 5 := by
    have h := congrArg (· % 6) he
    rw [Nat.mul_mod,Nat.pow_mod] at h
    have h1 : d % 6 < 6 := Nat.mod_lt _ (by decide)
    interval_cases d % 6 <;> norm_num at h <;> omega
  obtain ⟨x,y,z,hy,eq⟩ : ∃ x y z : ℤ, y ≠ 0 ∧ 2*x^2+3*y^2+5*z^2=m := by
    by_cases hv : 5 ∣ m
    · obtain ⟨t,ht⟩ := hv
      obtain ⟨a,b,c,h⟩ := reg t (hs.squarefree_of_dvd (by exact ⟨5,by omega⟩)) (by omega)
      have hp : 0 < a^2+b^2+6*c^2 := by rw [h]; omega
      rw [ht,Nat.cast_mul, Nat.cast_ofNat,← h]
      exact lift_five a b c hp
    by_contra bad
    exact (not_le.mpr (count m hs hm hv)) (count_obstruction m bad)
  refine ⟨d*x.natAbs,d*y.natAbs,d*z.natAbs,mul_pos hd (Int.natAbs_pos.mpr hy),?_⟩
  rw [← he]
  apply Nat.cast_injective (R := ℤ)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, mul_pow, Int.natAbs_sq]
  linear_combination (d:ℤ)^2 * eq

end OMA.R_oeis_a290472_R2_H3_R1
