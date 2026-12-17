import OMAReductions.R_oeis_a384275_R1

/-!
Scott R. Shannon's permutation conjecture for A384275.
The general greedy-sequence and finite-prefix lemmas are adapted from the
repository's proof of A353989. The recurrence argument is in the spirit of
Lagarias, Rains and Sloane, The EKG Sequence, §2. Here every even candidate
already shares a factor with the old term 2. If all recurrent prime divisors
are excluded, the bound supplied by the unused candidate 2p forces two
successive terms to equal p.
-/

namespace ShannonPermutation
open OMA.S_oeis_a384275

private lemma gcd_gt_one {d x y : ℕ} (hd : 1 < d) (hx : d ∣ x) (hy : d ∣ y)
    (hpos : 0 < x) : 1 < x.gcd y :=
  hd.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hpos) (Nat.dvd_gcd hx hy))

private lemma shared_prime {x y : ℕ} (h : 1 < x.gcd y) :
    ∃ p, p.Prime ∧ p ∣ x ∧ p ∣ y := by
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (ne_of_gt h)
  exact ⟨p, hp, hpd.trans (Nat.gcd_dvd_left _ _), hpd.trans (Nat.gcd_dvd_right _ _)⟩

private noncomputable def value (k : ℕ) : ℕ := (terms k).headD 0

private lemma value_zero : value 0 = 4 := rfl

private lemma value_succ (k : ℕ) : value (k + 1) = next (terms k) := rfl

private lemma bounded_list (l : List ℕ) : ∃ B, ∀ x ∈ l, x ≤ B := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
      obtain ⟨B, hB⟩ := ih
      refine ⟨max a B, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact le_max_left _ _
      · exact (hB x hx).trans (le_max_right _ _)

private lemma two_old (k : ℕ) : 2 ∈ (terms k).tail := by
  induction k with
  | zero => decide
  | succ k ih =>
      change 2 ∈ terms k
      exact List.mem_of_mem_tail ih

private def Old (k m : ℕ) : Prop := ∃ x ∈ (terms k).tail, 1 < m.gcd x

private lemma even_old {m : ℕ} (hm : 0 < m) (he : 2 ∣ m) (k : ℕ) : Old k m :=
  ⟨2, two_old k, gcd_gt_one (by decide : 1 < 2) he dvd_rfl hm⟩

private lemma step_spec (k : ℕ) (hk : 1 < value k) :
    0 < value (k + 1) ∧ value (k + 1) ∉ terms k ∧
      1 < (value (k + 1)).gcd (value k) ∧ Old k (value (k + 1)) := by
  obtain ⟨B,hB⟩ := bounded_list (terms k)
  let m := 2 * value k * (B+1)
  have hl : B+1 ≤ m := Nat.le_mul_of_pos_left _ (by omega)
  have h2 : 2 ∣ m := dvd_mul_of_dvd_left (dvd_mul_right 2 _) _
  have hv : value k ∣ m := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  apply Nat.sInf_mem (s := {x : ℕ | 0 < x ∧ x ∉ terms k ∧ 1 < x.gcd (value k) ∧ Old k x})
  exact ⟨m, by omega, fun hf => (by have := hB _ hf; omega),
    gcd_gt_one hk hv dvd_rfl (by omega), even_old (by omega) h2 k⟩

private lemma value_gt_one (k : ℕ) : 1 < value k := by
  induction k with
  | zero => rw [value_zero]; decide
  | succ k ih =>
      obtain ⟨hpos, _, hg, _⟩ := step_spec k ih
      exact hg.trans_le (Nat.le_of_dvd hpos (Nat.gcd_dvd_left _ _))

private lemma step (k : ℕ) :
    value (k + 1) ∉ terms k ∧
      1 < (value (k + 1)).gcd (value k) ∧ Old k (value (k + 1)) :=
  (step_spec k (value_gt_one k)).2

private lemma greedy {k m : ℕ} (hp : 0 < m) (hf : m ∉ terms k)
    (hg : 1 < m.gcd (value k)) (hb : Old k m) : value (k + 1) ≤ m := by
  rw [value_succ, next]
  exact Nat.sInf_le ⟨hp, hf, hg, hb⟩

private lemma mem_terms {k x : ℕ} :
    x ∈ terms k ↔ (x = 1 ∨ x = 2) ∨ ∃ i ≤ k, x = value i := by
  induction k with
  | zero => simp [terms, value_zero]; tauto
  | succ k ih =>
      change x ∈ value (k + 1) :: terms k ↔ _
      rw [List.mem_cons, ih]
      constructor
      · rintro (h | h | ⟨i, hi, h⟩)
        · exact Or.inr ⟨k + 1, le_rfl, h⟩
        · exact Or.inl h
        · exact Or.inr ⟨i, by omega, h⟩
      · rintro (h | ⟨i, hi, h⟩)
        · exact Or.inr (Or.inl h)
        · obtain hlt | heq := lt_or_eq_of_le hi
          · exact Or.inr (Or.inr ⟨i, by omega, h⟩)
          · exact Or.inl (heq ▸ h)

private lemma value_injective : Function.Injective value := by
  have distinct {i j : ℕ} (hij : i < j) : value i ≠ value j := by
    cases j with
    | zero => omega
    | succ j =>
        intro he
        exact (step j).1 (mem_terms.mpr (Or.inr ⟨i, by omega, he.symm⟩))
  intro i j h
  rcases lt_trichotomy i j with hij | hij | hij
  · exact False.elim (distinct hij h)
  · exact hij
  · exact False.elim (distinct hij h.symm)

private lemma eventually_gt (B : ℕ) : ∃ N, ∀ k ≥ N, B < value k := by
  have hfin : (value ⁻¹' Set.Iic B).Finite :=
    (Set.finite_Iic B).preimage value_injective.injOn
  obtain ⟨N, hN⟩ := hfin.bddAbove
  refine ⟨N + 1, fun k hk => ?_⟩
  by_contra! hv
  have hle : k ≤ N := hN hv
  omega

private def Often (P : ℕ → Prop) : Prop := ∀ N, ∃ k ≥ N, P (value k)

private def Visited (x : ℕ) : Prop := ∃ k, value k = x

private lemma missing_fresh {x : ℕ} (hx : 2 < x) (h : ¬ Visited x) (k : ℕ) :
    x ∉ terms k := by
  intro hm
  rcases mem_terms.mp hm with (he | he) | ⟨i, _, he⟩
  · omega
  · omega
  · exact h ⟨i, he.symm⟩

private lemma visited_of_often {p m : ℕ} (hp : 1 < p) (hm : 2 < m)
    (ho : Often (fun y => p ∣ y)) (hpm : p ∣ m)
    (hold : ∃ i, ∀ k ≥ i, Old k m) : Visited m := by
  by_contra h
  obtain ⟨N,hN⟩ := eventually_gt m
  obtain ⟨i,hi⟩ := hold
  obtain ⟨k,hk,hpk⟩ := ho (max N i)
  exact (not_le_of_gt (hN (k+1) (by omega)))
    (greedy (by omega) (missing_fresh hm h k)
      (gcd_gt_one hp hpm hpk (by omega)) (hi k (by omega)))

private lemma often_of_large_visited {P : ℕ → Prop}
    (h : ∀ B, ∃ x > B, P x ∧ Visited x) : Often P := by
  intro N
  obtain ⟨B, hB⟩ := bounded_list (terms N)
  obtain ⟨x, hx, hPx, k, rfl⟩ := h B
  refine ⟨k, ?_, hPx⟩
  by_contra! hlt
  exact (not_le_of_gt hx) (hB _ (mem_terms.mpr (Or.inr ⟨k, hlt.le, rfl⟩)))

private lemma not_often {P : ℕ → Prop} (h : ¬ Often P) :
    ∃ N, ∀ k ≥ N, ¬ P (value k) := by
  unfold Often at h
  push Not at h
  exact h

private lemma uniform_late {P : ℕ → ℕ → Prop}
    (h : ∀ b, ∃ N, ∀ k ≥ N, P b k) (B : ℕ) :
    ∃ N, ∀ k ≥ N, ∀ b ≤ B, P b k := by
  induction B with
  | zero =>
      obtain ⟨N, hN⟩ := h 0
      exact ⟨N, fun k hk b hb => (Nat.eq_zero_of_le_zero hb).symm ▸ hN k hk⟩
  | succ B ih =>
      obtain ⟨M, hM⟩ := ih
      obtain ⟨N, hN⟩ := h (B + 1)
      refine ⟨max M N, fun k hk b hb => ?_⟩
      obtain hlt | rfl := lt_or_eq_of_le hb
      · exact hM k ((le_max_left _ _).trans hk) b (by omega)
      · exact hN k ((le_max_right _ _).trans hk)

private lemma large_joint (p B : ℕ) (hp : 1 < p) :
    ∃ x, B < x ∧ 2 < x ∧ 2 ∣ x ∧ p ∣ x := by
  let x := (2*p)*(B+3)
  have h : B+3 ≤ x := Nat.le_mul_of_pos_left _ (by omega)
  exact ⟨x, by omega, by omega, dvd_mul_of_dvd_left (dvd_mul_right 2 _) _,
    dvd_mul_of_dvd_left (dvd_mul_left p _) _⟩

private lemma even_often_of_prime {p : ℕ} (hp : 1 < p) (ho : Often (fun y => p ∣ y)) :
    Often (fun y => 2 ∣ y) := by
  apply often_of_large_visited
  intro B
  obtain ⟨x,hx,hx2,he,hp'⟩ := large_joint p B hp
  exact ⟨x,hx,he,visited_of_often hp hx2 ho hp' ⟨0, fun k _ => even_old (by omega) he k⟩⟩

private lemma small_multiple {p x : ℕ} (_hp : 0 < p) (hx : 0 < x)
    (hd : p ∣ x) (hle : x ≤ 2*p) (hne : x ≠ 2*p) : x = p := by
  obtain ⟨c,rfl⟩ := hd
  have hc : c < 2 := by
    by_contra! hh
    have := Nat.mul_le_mul_left p hh
    omega
  interval_cases c <;> simp_all

private lemma even_often : Often (fun y => 2 ∣ y) := by
  classical
  by_contra he
  have hbound : ∃ B, ∀ x > B, 2 ∣ x → ¬ Visited x := by
    by_contra! h
    exact he (often_of_large_visited (fun B => by
      obtain ⟨x,hx,hev,hv⟩ := h B
      exact ⟨x,hx,hev,hv⟩))
  obtain ⟨B,hB⟩ := hbound
  have late (p : ℕ) : ∃ N, ∀ k ≥ N, p.Prime → ¬ p ∣ value k := by
    by_cases hp : p.Prime
    · obtain ⟨N,hN⟩ := not_often (fun ho => he (even_often_of_prime hp.one_lt ho))
      exact ⟨N, fun k hk _ => hN k hk⟩
    · exact ⟨0, fun _ _ h => False.elim (hp h)⟩
  obtain ⟨k,hk⟩ := uniform_late late B
  obtain ⟨p,hp,hp1,hp0⟩ := shared_prime (step k).2.1
  have hbig : B < p := by
    by_contra! h
    exact hk k le_rfl p h hp hp0
  have hp2 := hp.one_lt
  have hf : ¬ Visited (2*p) := hB _ (by omega) (dvd_mul_right 2 p)
  have small (j : ℕ) (hj : p ∣ value j) (hj' : p ∣ value (j+1)) :
      value (j+1) = p := by
    have hpos := value_gt_one (j+1)
    apply small_multiple (by omega) (by omega) hj' _ (fun eq => hf ⟨_,eq⟩)
    exact greedy (by omega) (missing_fresh (by omega) hf j)
      (gcd_gt_one hp2 (dvd_mul_left p 2) hj (by omega))
      (even_old (by omega) (dvd_mul_right 2 p) j)
  have h1 := small k hp0 hp1
  obtain ⟨q,hq,hq2,hq1⟩ := shared_prime (step (k+1)).2.1
  rw [h1] at hq1
  have heq : q = p := ((Nat.dvd_prime hp).mp hq1).resolve_left hq.ne_one
  have h2 := small (k+1) hp1 (heq ▸ hq2)
  have hi := value_injective (h1.trans h2.symm)
  omega

private lemma all_visited {m : ℕ} (hm : 2 < m) : Visited m := by
  obtain ⟨p,hp,hpm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  have ev {x : ℕ} (hx : 2 < x) (he : 2 ∣ x) : Visited x :=
    visited_of_often (by decide : 1 < 2) hx even_often he
      ⟨0, fun k _ => even_old (by omega) he k⟩
  have ho : Often (fun y => p ∣ y) := by
    apply often_of_large_visited
    intro B
    obtain ⟨x,hx,hx2,he,hd⟩ := large_joint p B hp.one_lt
    exact ⟨x,hx,hd,ev hx2 he⟩
  obtain ⟨i,_,hi⟩ := ho 0
  apply visited_of_often hp.one_lt hm ho hpm
  refine ⟨i+1, ?_⟩
  rintro (_ | j) hj
  · omega
  · exact ⟨value i, mem_terms.mpr (Or.inr ⟨i,by omega,rfl⟩),
      gcd_gt_one hp.one_lt hpm hi (by omega)⟩

private lemma value_gt_two (k : ℕ) : 2 < value k := by
  cases k with
  | zero => rw [value_zero]; decide
  | succ k =>
    have h : value (k+1) ≠ 2 := fun he =>
      (step k).1 (he ▸ List.mem_of_mem_tail (two_old k))
    have := value_gt_one (k+1)
    omega

private lemma terms_length (k : ℕ) : (terms k).length = k + 3 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [terms, List.length_cons, ih]

private lemma a_one : a 1 = 1 := rfl
private lemma a_two : a 2 = 2 := rfl

private lemma a_add_three (k : ℕ) : a (k + 3) = value k := by
  unfold a
  rw [List.getD_reverse _ (by rw [terms_length]; omega), terms_length]
  have h : k + 3 + 3 - 1 - (k + 3 - 1) = 3 := by omega
  rw [h]
  cases k <;> rfl

private lemma index_cases {n : ℕ} (hn : 1 ≤ n) : n = 1 ∨ n = 2 ∨ ∃ k, n = k+3 := by
  by_cases h : n = 1
  · exact Or.inl h
  by_cases h' : n = 2
  · exact Or.inr (Or.inl h')
  exact Or.inr (Or.inr ⟨n-3, by omega⟩)

private lemma bijective : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    change 1 ≤ a n
    rcases index_cases hn with rfl | rfl | ⟨i,rfl⟩
    · decide
    · rw [a_two]; decide
    · rw [a_add_three]; exact (value_gt_one i).le
  · intro n hn m hm he
    rcases index_cases hn with rfl | rfl | ⟨i,rfl⟩ <;>
      rcases index_cases hm with rfl | rfl | ⟨j,rfl⟩ <;>
      simp only [a_one, a_two, a_add_three] at he ⊢
    all_goals first | omega | exact value_injective he | have := value_gt_two i; omega |
      have := value_gt_two j; omega | rw [value_injective he]
  · intro m hm
    change 1 ≤ m at hm
    rcases index_cases hm with rfl | rfl | ⟨j,rfl⟩
    · exact ⟨1,by decide,a_one⟩
    · exact ⟨2,by decide,a_two⟩
    · obtain ⟨k,hk⟩ := all_visited (by omega : 2 < j+3)
      exact ⟨k+3,by change 1 ≤ k+3; omega,(a_add_three k).trans hk⟩

end ShannonPermutation

theorem OMA.solution : OMA.R_oeis_a384275_R1.H1 :=
  ShannonPermutation.bijective
