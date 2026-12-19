import OMAStatements.S_oeis_a301303

/-!
Doubling the coordinates rotates the exponent of two modulo three.
For even inputs this gives an exact count identity. Multiplying the
coordinates by a cube also preserves the weighted norm condition.
Hence any minimal failure outside the list has no factor four and
every nontrivial sixth power divisor leaves a listed base.
H1 alone gives the converse of the proposed singleton restriction.
Parity and counting arguments adapted from our A300356 (PR #303194).
-/
namespace OMA.R_oeis_a301303_R1
open OMA.S_oeis_a301303

def H1 : Prop :=
  (∀ n ∈ ([1,2,4,3,7,115,151,219,267,1151,1367] : List ℕ), a n = 1) ∧
  (∀ m ∈ ({3,7,115,151,219,267,1151,1367} : Finset ℕ), 1 < a (4*m))

def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ¬ 4 ∣ n →
    n ∉ ([1,2,3,7,115,151,219,267,1151,1367] : List ℕ) →
    (∀ d m : ℕ, 1 < d → n = d^6*m →
      m ∈ ([1,2,3,7,115,151,219,267,1151,1367] : List ℕ)) → 1 < a n

theorem finite_reps (n : ℕ) :
    {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite := by
  apply (Set.finite_Iic (n,n,n,n)).subset
  rintro ⟨x,y,z,w⟩ h
  have he : x^2 + y^2 + z^2 + w^2 = n := h.1
  change x ≤ n ∧ y ≤ n ∧ z ≤ n ∧ w ≤ n
  exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

private lemma residues (x : ℕ) :
    (x % 2 = 0 ∧ (x^2 % 8 = 0 ∨ x^2 % 8 = 4)) ∨
    (x % 2 = 1 ∧ x^2 % 8 = 1) := by
  have h : x^2 % 8 = (x%8)^2 % 8 := Nat.pow_mod x 2 8
  have b := Nat.mod_lt x (by decide : 0 < 8)
  generalize he : x % 8 = a at h b
  interval_cases a <;> norm_num at h <;> omega

private lemma halve {x y z w n : ℕ} (h : x^2+y^2+z^2+w^2 = 4*n)
    (e : n%2 = 0 ∨ x%2 = 0) :
    ∃ a b c d : ℕ, x=2*a ∧ y=2*b ∧ z=2*c ∧ w=2*d ∧ a^2+b^2+c^2+d^2=n := by
  have par : x%2=0 ∧ y%2=0 ∧ z%2=0 ∧ w%2=0 := by
    have := residues x
    have := residues y
    have := residues z
    have := residues w
    omega
  refine ⟨x/2,y/2,z/2,w/2, by omega,by omega,by omega,by omega,?_⟩
  have eq (a : ℕ) (ha : a%2=0) : a^2 = 4*(a/2)^2 := by
    calc
      _ = (2*(a/2))^2 := congrArg (· ^ 2) (by omega)
      _ = _ := by ring
  rw [eq x par.1,eq y par.2.1,eq z par.2.2.1,eq w par.2.2.2] at h
  omega

theorem rotate (v : ℕ) :
    (∃ k m : ℕ, k ≤ 2 ∧ 0 < m ∧ 4*v = 2^k*m^3) ↔
    ∃ k m : ℕ, k ≤ 2 ∧ 0 < m ∧ v = 2^k*m^3 := by
  constructor
  · rintro ⟨k,m,hk,hm,e⟩
    by_cases h : k = 2
    · subst k
      exact ⟨0,m,by decide,hm,by norm_num at e ⊢; omega⟩
    have ev : Even m := by
      rcases Nat.even_or_odd m with he|ho
      · exact he
      obtain ⟨t,ht⟩ := (ho.pow : Odd (m^3))
      interval_cases k <;> norm_num at e <;> omega
    obtain ⟨u,hu⟩ := ev
    rw [hu,show (u+u)^3=8*u^3 by ring] at e
    refine ⟨k+1,u,by omega,by omega,?_⟩
    rw [pow_succ]
    nlinarith
  · rintro ⟨k,m,hk,hm,rfl⟩
    interval_cases k
    · exact ⟨2,m,by decide,hm,by ring⟩
    · exact ⟨0,2*m,by decide,by omega,by ring⟩
    · exact ⟨1,2*m,by decide,by omega,by ring⟩

theorem twice (n x y z w : ℕ) :
    P (4*n) (2*x) (2*y) (2*z) (2*w) ↔ P n x y z w := by
  unfold P
  rw [show (2*x)^2+23*(2*y)^2 = 4*(x^2+23*y^2) by ring,rotate,
    show (2*x)^2+(2*y)^2+(2*z)^2+(2*w)^2=4*(x^2+y^2+z^2+w^2) by ring]
  simp

theorem inject (n m d : ℕ) (hd : 0 < d)
    (h : ∀ x y z w, P n x y z w → P m (d*x) (d*y) (d*z) (d*w)) : a n ≤ a m := by
  unfold a
  refine Set.ncard_le_ncard_of_injOn
    (fun t => (d*t.1,d*t.2.1,d*t.2.2.1,d*t.2.2.2))
    (fun _ ht => h _ _ _ _ ht) ?_ (finite_reps _)
  rintro ⟨x,y,z,w⟩ _ ⟨u,v,b,c⟩ _ he
  simpa only [Prod.mk.injEq,mul_right_inj' hd.ne'] using he

theorem sixth (n d : ℕ) (hd : 0 < d) : a n ≤ a (d^6*n) := by
  apply inject n _ (d^3) (by positivity)
  rintro x y z w ⟨e,hx,hz,k,m,hk,hm,eq⟩
  refine ⟨?_,Nat.mul_le_mul_left _ hx,Nat.mul_le_mul_left _ hz,
    k,d^2*m,hk,by positivity,?_⟩
  · rw [← e]; ring
  · linear_combination d^6*eq

theorem exact4 (n : ℕ) (hn : Even n) : a (4*n) = a n := by
  let reps := fun m => {t : ℕ × ℕ × ℕ × ℕ | P m t.1 t.2.1 t.2.2.1 t.2.2.2}
  let f := fun t : ℕ × ℕ × ℕ × ℕ => (2*t.1,2*t.2.1,2*t.2.2.1,2*t.2.2.2)
  have im : f '' reps n = reps (4*n) := by
    refine Set.Subset.antisymm (Set.image_subset_iff.mpr (fun _ ht => (twice _ _ _ _ _).mpr ht)) ?_
    rintro ⟨x,y,z,w⟩ ht
    change P (4*n) x y z w at ht
    obtain ⟨i,j,l,m,rfl,rfl,rfl,rfl,_⟩ := halve ht.1 (Or.inl (Nat.even_iff.mp hn))
    exact ⟨(i,j,l,m),(twice _ _ _ _ _).mp ht,rfl⟩
  change (reps (4*n)).ncard = (reps n).ncard
  rw [← im]
  apply Set.ncard_image_of_injective
  rintro ⟨b,c,d,e⟩ ⟨i,j,k,l⟩ h
  simp only [f,Prod.mk.injEq] at *
  omega

theorem powers (h : H1) (k : ℕ) : a (2^k) = 1 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => exact h.1 1 (by decide)
    | 1 => exact h.1 2 (by decide)
    | 2 => exact h.1 4 (by decide)
    | k+3 =>
      rw [show 2^(k+3) = 4*2^(k+1) by ring,exact4]
      · exact ih _ (by omega)
      · rw [pow_succ']; exact even_two.mul_right _

theorem converse (h : H1) (n : ℕ) (e : (∃ k : ℕ, n=2^k) ∨
    n ∈ ({3,7,115,151,219,267,1151,1367} : Finset ℕ)) : a n = 1 := by
  rcases e with ⟨k,rfl⟩|hm
  · exact powers h k
  · exact h.1 _ (by simp at hm ⊢; tauto)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a301303.main := by
  intro h rest n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases div : 4 ∣ n
    · obtain ⟨m,rfl⟩ := div
      obtain ⟨pos,cls⟩ := ih m (by omega) (by omega)
      have le := inject m (4*m) 2 (by decide) (fun _ _ _ _ => (twice _ _ _ _ _).mpr)
      refine ⟨by omega,fun eq => ?_⟩
      rcases cls (by omega) with ⟨k,rfl⟩|ht
      · exact Or.inl ⟨k+2,by ring⟩
      · have := h.2 m ht; omega
    by_cases mem : n ∈ ([1,2,3,7,115,151,219,267,1151,1367] : List ℕ)
    · have eq := h.1 n (by simp at mem ⊢; tauto)
      refine ⟨by omega,fun _ => ?_⟩
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|hs
      · exact Or.inl ⟨0,rfl⟩
      · exact Or.inl ⟨1,rfl⟩
      · exact Or.inr (by simpa using hs)
    suffices 1 < a n from ⟨by omega,by intro; omega⟩
    by_contra! small
    apply (not_lt.mpr small)
    apply rest n hn div mem
    intro d m hd he
    have hm : 0 < m := Nat.pos_of_ne_zero (by intro ez; rw [ez,mul_zero] at he; omega)
    have lt : m < n := by
      rw [he]; exact lt_mul_of_one_lt_left hm (one_lt_pow₀ hd (by decide))
    obtain ⟨hp,hc⟩ := ih m lt hm
    have le := sixth m d (by omega)
    rw [← he] at le
    rcases hc (by omega) with ⟨k,rfl⟩|hs
    · match k with
      | 0 => decide
      | 1 => decide
      | k+2 =>
        exfalso
        apply div
        exact ⟨d^6*2^k,by rw [he]; ring⟩
    · simp at hs ⊢; tauto

end OMA.R_oeis_a301303_R1
