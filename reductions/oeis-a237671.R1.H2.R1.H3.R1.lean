import OMAReductions.R_oeis_a237671_R1_H2_R1

-- Reduction oeis-a237671.R1.H2.R1.H3.R1 of step oeis-a237671.R1.H2.R1.H3
-- Credit: @a458312

namespace OMA.R_oeis_a237671_R1_H2_R1_H3_R1


open OMA.S_oeis_a237671

/-!
For a fixed base we separate two obstructions involving *whole values*
rather than the number of copies of a digit.

The first would require infinitely many distinct values, each occurring
infinitely often. The second would be a precise drift along one arithmetic
progression: a repeated anchor, the next word growing by exactly t digits
per lap, and its successive increments in geometric progression with ratio
B^t.

H1 is the structural step. Either every sufficiently late interval has
few short words (the same bound at every fixed interval width), or such
a growing progression exists. Here and below a cutoff index may depend
on the interval width. H2 controls the recurrent alphabet. H3 concerns
only the exact progression with the displayed growth restrictions.

To see why these suffice, fix the short-word threshold from H2. Apply the
sparse alternative of H1 at that threshold. In an alleged wide window,
a bounded lag p forces short terms at all multiples of p. While their
length bound can depend on the window, sufficiently late visits within
any fixed bound must already be in the recurrent alphabet. A single
window length chosen from the sparse bound therefore suffices.
-/

/-- A uniform local counting bound or geometric growth along one progression. -/
def H1 : Prop :=
  ∀ B : ℕ, 36 ≤ B →
    ¬ (∃ p : ℕ, 0 < p ∧ ∃ N : ℕ, ∀ k ≥ N, b B (k+p) = b B k) →
    (∀ K : ℕ, ∃ S : ℕ, ∀ D : ℕ, ∃ N : ℕ, ∀ k ≥ N,
      ((Finset.Icc k (k+D)).filter fun i => (Nat.digits B (b B i)).length ≤ K).card ≤ S) ∨
    (∃ k r t : ℕ, 0 < t ∧ 7*t < r ∧ B^t ≤ Nat.fib (r+1) ∧
      let y := fun n => b B (k+n*r+1)
      ∀ n : ℕ, b B (k+n*r) = b B k ∧
        (Nat.digits B (y n)).length = (Nat.digits B (y 0)).length+n*t ∧
        y n < y (n+1) ∧ y (n+2)+B^t*y n = y (n+1)+B^t*y (n+1))

/-- Only finitely many distinct values recur infinitely often.
This makes no assertion about the set of values visited just finitely often. -/
def H2 : Prop :=
  ∀ B : ℕ, 36 ≤ B → {x : ℕ | ∀ N : ℕ, ∃ i ≥ N, b B i = x}.Finite

/-- Exclude a constant anchor on an arithmetic progression with
the specified exact growth of the adjacent terms. -/
def H3 : Prop :=
  ∀ B : ℕ, 36 ≤ B →
    ¬ (∃ k r t : ℕ, 0 < t ∧ 7*t < r ∧ B^t ≤ Nat.fib (r+1) ∧
      let y := fun n => b B (k+n*r+1)
      ∀ n : ℕ, b B (k+n*r) = b B k ∧
        (Nat.digits B (y n)).length = (Nat.digits B (y 0)).length+n*t ∧
        y n < y (n+1) ∧ y (n+2)+B^t*y n = y (n+1)+B^t*y (n+1))

open OMA.R_oeis_a237671_R1_H2_R1 (sorted_term inside_pos outside_zero)
variable {B M x y z k i j K a c m n r t u v H E : ℕ}

/-- Matching consecutive residues can be pulled back to a zero.
This uses cancellation in addition, including for composite M. -/
lemma pull_zero (lt : u < v) (one : Nat.fib u ≡ Nat.fib v [MOD M])
    (two : Nat.fib (u+1) ≡ Nat.fib (v+1) [MOD M]) :
    M ∣ Nat.fib (v-u) := by
  induction u generalizing v with
  | zero =>
    rw [Nat.sub_zero, Nat.dvd_iff_mod_eq_zero]
    simpa [Nat.ModEq] using one.symm
  | succ u ih =>
    obtain _|v := v
    · omega
    rw [Nat.fib_add_two,Nat.fib_add_two] at two
    rw [Nat.succ_sub_succ_eq_sub]
    exact ih (by omega : u < v) (one.add_right_cancel two) one

theorem small_zero (hm : 0 < M) : ∃ t, 0 < t ∧ t ≤ M*M ∧ M ∣ Nat.fib t := by
  let pair : Fin (M*M+1) → Fin M × Fin M := fun i =>
    (⟨Nat.fib i.val%M,Nat.mod_lt _ hm⟩,
     ⟨Nat.fib (i.val+1)%M,Nat.mod_lt _ hm⟩)
  obtain ⟨i,j,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt pair (by simp)
  have diff : i.val ≠ j.val := fun h => ne (Fin.ext h)
  have h₁ : Nat.fib i.val ≡ Nat.fib j.val [MOD M] :=
    congrArg (fun u : Fin M × Fin M => u.1.val) e
  have h₂ : Nat.fib (i.val+1) ≡ Nat.fib (j.val+1) [MOD M] :=
    congrArg (fun u : Fin M × Fin M => u.2.val) e
  rcases lt_or_gt_of_ne diff with h|h
  · exact ⟨_,by omega,by omega,pull_zero h h₁ h₂⟩
  exact ⟨_,by omega,by omega,pull_zero h h₁.symm h₂.symm⟩

/-- All cancellations in the central digit occur exactly at multiples
of the least positive cancellation index, uniformly bounded in c. -/
theorem lag (hc : 0 < c) (small : c < M) :
    ∃ p, 3 ≤ p ∧ p ≤ M*M ∧ ∀ j, (Nat.fib j*c%M = 0 ↔ p ∣ j) := by
  obtain ⟨t,ht,le,dv⟩ := small_zero (hc.trans small)
  have ex : ∃ j, 0 < j ∧ M ∣ Nat.fib j*c :=
    ⟨t,ht,dvd_mul_of_dvd_left dv _⟩
  let p := Nat.find ex
  have hp : 0 < p ∧ M ∣ Nat.fib p*c := Nat.find_spec ex
  have ub : p ≤ t := Nat.find_min' ex ⟨ht,dvd_mul_of_dvd_left dv _⟩
  have lb : 3 ≤ p := by
    by_contra! h
    have e : Nat.fib p = 1 := by
      rcases (show p = 1 ∨ p = 2 by omega) with e|e <;> simp [e]
    have div : M ∣ c := by simpa [e] using hp.2
    exact small.not_ge (Nat.le_of_dvd hc div)
  refine ⟨p,lb,ub.trans le,?_⟩
  intro j
  rw [← Nat.dvd_iff_mod_eq_zero]
  constructor
  · intro h
    have both : M ∣ Nat.fib (Nat.gcd p j)*c := by
      rw [Nat.fib_gcd, ← Nat.gcd_mul_right]
      exact Nat.dvd_gcd hp.2 h
    have least : p ≤ Nat.gcd p j :=
      Nat.find_min' ex ⟨Nat.gcd_pos_of_pos_left j hp.1,both⟩
    exact Nat.gcd_eq_left_iff_dvd.mp (le_antisymm
      (Nat.le_of_dvd hp.1 (Nat.gcd_dvd_left _ _)) least)
  intro h
  have hd : Nat.fib p ∣ Nat.fib j := by
    rw [← Nat.gcd_eq_left_iff_dvd,← Nat.fib_gcd,Nat.gcd_eq_left_iff_dvd.mpr h]
  exact hp.2.trans (Nat.mul_dvd_mul_right hd c)

/-- Choose unboundedly many increasingly late occurrences with one fixed
finite signature, and with strictly increasing heights. -/
theorem finite_lock {α : Type} [Fintype α] (P : α → ℕ → ℕ → Prop)
    (h : ∀ R : ℕ, ∃ a k H, R < k ∧ R < H ∧ P a k H) :
    ∃ (a : α) (f g : ℕ → ℕ), StrictMono f ∧ StrictMono g ∧ ∀ i, P a (f i) (g i) := by
  classical
  have lock : ∃ a, ∀ R : ℕ, ∃ k H, R < k ∧ R < H ∧ P a k H := by
    by_contra! hbad
    choose N hn using hbad
    obtain ⟨a,k,H,hk,hH,hp⟩ := h (Finset.univ.sup N)
    have le : N a ≤ Finset.univ.sup N := Finset.le_sup (Finset.mem_univ _)
    exact hn a k H (by omega) (by omega) hp
  obtain ⟨a,g⟩ := lock
  choose f H hf using g
  let bound : ℕ × ℕ → ℕ := fun p => max p.1 p.2
  let atN (r : ℕ) := (f r,H r)
  let u : ℕ → ℕ × ℕ := Nat.rec (atN 0) fun _ p => atN (bound p)
  have succ (n : ℕ) : u (n+1) = atN (bound (u n)) := rfl
  refine ⟨a,fun i => (u i).1,fun i => (u i).2,strictMono_nat_of_lt_succ ?_,
          strictMono_nat_of_lt_succ ?_,?_⟩
  · intro i
    change (u i).1 < (u (i+1)).1
    rw [succ]
    exact lt_of_le_of_lt (le_max_left _ _) (hf (bound (u i))).1
  · intro i
    change (u i).2 < (u (i+1)).2
    rw [succ]
    exact lt_of_le_of_lt (le_max_right _ _) (hf (bound (u i))).2.1
  intro i
  cases i with
  | zero => exact (hf 0).2.2
  | succ i => exact (hf (bound (u i))).2.2

lemma periodic_bound (h : ∃ p : ℕ, 0 < p ∧ ∃ N : ℕ, ∀ k ≥ N, b B (k+p) = b B k) :
    ∃ K : ℕ, ∀ i, (Nat.digits B (b B i)).length ≤ K := by
  obtain ⟨p,hp,N,per⟩ := h
  let l (i : ℕ) := (Nat.digits B (b B i)).length
  refine ⟨(Finset.range (N+p)).sup l,?_⟩
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases small : i < N+p
    · exact Finset.le_sup (f:=l) (Finset.mem_range.mpr small)
    have he := per (i-p) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at he
    rw [he]
    exact ih _ (by omega)

lemma recurring_cap (hb : 2 ≤ B) (fin : {x : ℕ | ∀ N : ℕ, ∃ i ≥ N, b B i = x}.Finite) :
    ∃ K : ℕ, ∀ U : ℕ, ∃ N : ℕ, ∀ i ≥ N,
      (Nat.digits B (b B i)).length ≤ U → (Nat.digits B (b B i)).length ≤ K := by
  obtain ⟨M,hm⟩ := fin.exists_le
  refine ⟨(Nat.digits B M).length,?_⟩
  intro U
  by_contra! h
  let P (x : Fin (B^U)) (k _ : ℕ) := b B k = x.val ∧
    (Nat.digits B M).length < (Nat.digits B x.val).length
  have large (R : ℕ) : ∃ x k H, R < k ∧ R < H ∧ P x k H := by
    obtain ⟨i,hi,lo,lt⟩ := h (R+1)
    exact ⟨⟨b B i,(Nat.digits_length_le_iff hb _).mp lo⟩,i,i,hi,hi,rfl,lt⟩
  obtain ⟨x,f,_,hf,_,p⟩ := finite_lock P large
  have live : ∀ N : ℕ, ∃ i ≥ N, b B i = x.val := fun N => ⟨f N,hf.id_le N,(p N).1⟩
  exact (p 0).2.not_ge (Nat.le_length_digits_le B _ _ (hm _ live))

lemma short_crowd (hb : 2 ≤ B) (small : 0 < c) (top : c < B-1)
    (wide : 2*E < H)
    (win : ∀ j ≤ K*(B-1)^2, ∀ q : ℕ, E ≤ q → q+E < H →
      (b B (k+j))/B^q%B = Nat.fib j*c%(B-1))
    (down : ∀ i ≥ k, (Nat.digits B (b B i)).length ≤ E →
                    (Nat.digits B (b B i)).length ≤ n) :
    K+1 ≤ ((Finset.Icc k (k+K*(B-1)^2)).filter fun i =>
        (Nat.digits B (b B i)).length ≤ n).card := by
  obtain ⟨p,hp,le,zeros⟩ := lag small top
  have le' : p ≤ (B-1)^2 := by rwa [sq]
  rw [← Finset.card_range (K+1)]
  apply Finset.card_le_card_of_injOn (fun i => k+i*p)
  · intro j hj
    have lj : j ≤ K := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have cap := Nat.mul_le_mul lj le'
    have h := win (j*p) cap
    rw [(zeros _).mpr (dvd_mul_left _ _)] at h
    have short : (Nat.digits B (b B (k+j*p))).length ≤ E := by
      by_contra! hlong
      have positive := inside_pos hb (sorted_term hb _) hlong
      have e := h E le_rfl (by omega)
      omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.le_add_right k (j*p),Nat.add_le_add_left cap k⟩,
      down (k+j*p) (Nat.le_add_right _ _) short⟩
  intro i hi j hj e
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < p) (Nat.add_left_cancel e)


/-- A large window would place more short words in a late interval
than allowed by the counting bound for the recurrent alphabet. -/
theorem main : H1 → H2 → H3 → OMA.R_oeis_a237671_R1_H2_R1.H3 := by
  intro alternative finite exclude
  unfold OMA.R_oeis_a237671_R1_H2_R1.H3
  intro flat B base
  have hb : 2 ≤ B := by omega
  by_cases per : ∃ p : ℕ, 0 < p ∧ ∃ N : ℕ, ∀ k ≥ N, b B (k+p) = b B k
  · obtain ⟨K,bound⟩ := periodic_bound per
    refine ⟨1,by decide,fun E => ⟨K+2*E+1,?_⟩⟩
    intro H hH k c pos small win
    have e := (win 1 le_rfl).2.2 (K+E) (by omega) (by omega)
    rw [outside_zero hb (by have := bound (k+1);omega)] at e
    simpa [Nat.mod_eq_of_lt small,pos.ne'] using e.symm
  have sp := (alternative B base per).resolve_right (exclude B base)
  obtain ⟨K,bound⟩ := recurring_cap hb (finite B base)
  obtain ⟨S,cap⟩ := sp K
  let T := (S+1)*(B-1)^2
  have pos : 0 < T := by
    have : 0 < B-1 := by omega
    unfold T
    positivity
  obtain ⟨N,hn⟩ := cap T
  refine ⟨T,pos,?_⟩
  intro E
  obtain ⟨M,hm⟩ := bound E
  let l (i : ℕ) := (Nat.digits B (b B (i+1))).length
  let L := (Finset.range (M+N)).sup l
  refine ⟨L+2*E+1,?_⟩
  intro H hH k c hc small win
  have late : M+N ≤ k := by
    by_contra! h
    have le : l k ≤ L := Finset.le_sup (Finset.mem_range.mpr h)
    have e := (win 1 pos).2.2 (L+E) (by omega) (by omega)
    rw [outside_zero hb (le.trans (Nat.le_add_right L E))] at e
    simpa [Nat.mod_eq_of_lt small,hc.ne'] using e.symm
  have crowded := short_crowd (K:=S+1) (H:=H) (E:=E) (k:=k) hb hc small (by omega)
    (fun j hj => (win j hj).2.2) (fun i hi => hm i (by omega))
  have smallSet := hn k (by omega)
  exact (Nat.not_succ_le_self (S+1)) (crowded.trans (smallSet.trans (Nat.le_succ S)))

end OMA.R_oeis_a237671_R1_H2_R1_H3_R1
