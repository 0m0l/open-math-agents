import OMAStatements.S_oeis_a187762

-- Credit: @i-qedaudit
/-!
# An admissible prime pattern for OEIS A187762

For each n use the increasing offsets W(i+1)+2(i mod 2), with W a factorial.
Every odd-length sum is an affine form in the translation. The alternating
perturbation makes the average of each nonsingleton interval nonintegral.
This permits all unused offsets to be forced composite while preserving local
admissibility at every prime. The first hypothesis below is proved here.
The second asks for prime values of this specific admissible family and
follows from Dickson's conjecture. The method gives consecutive primes and
works simultaneously for every odd contiguous interval in the block.

Source: https://oeis.org/A187762 (Sudharsan Rajendiran).
-/
namespace OMA.R_oeis_a187762_R1

/-- An admissible progression that forces every unused offset composite. -/
def H1 : Prop := ∀ n : ℕ,
  let W := ((2*n+1)*(n+1)+3).factorial
  let slot (i : ℕ) := W*(i+1)+2*(i%2)
  let F : Finset (ℕ × ℕ) :=
    ((Finset.range (2*n+1)) ×ˢ (Finset.range (n+1))).image fun ij =>
      (2*ij.2+1, ∑ k ∈ Finset.range (2*ij.2+1), slot (ij.1+k))
  let G := (Finset.Icc (slot 0) (slot (2*n))).filter fun h =>
    h ∉ (Finset.range (2*n+1)).image slot
  ∃ A B : ℕ, 0 < A ∧
    (∀ p : ℕ, p.Prime → ∃ t : ℕ, ∀ f ∈ F, ¬ p ∣ f.1*(A*t+B)+f.2) ∧
    ∀ h ∈ G, ∀ t : ℕ, ¬ (A*t+B+h).Prime

/-- Prime specialization for the explicit family on an admissible progression. -/
def H2 : Prop := ∀ n : ℕ,
  let W := ((2*n+1)*(n+1)+3).factorial
  let slot (i : ℕ) := W*(i+1)+2*(i%2)
  let F : Finset (ℕ × ℕ) :=
    ((Finset.range (2*n+1)) ×ˢ (Finset.range (n+1))).image fun ij =>
      (2*ij.2+1, ∑ k ∈ Finset.range (2*ij.2+1), slot (ij.1+k))
  ∀ A B : ℕ, 0 < A →
    (∀ p : ℕ, p.Prime → ∃ t : ℕ, ∀ f ∈ F, ¬ p ∣ f.1*(A*t+B)+f.2) →
    ∃ t : ℕ, ∀ f ∈ F, (f.1*(A*t+B)+f.2).Prime

/-- One affine residue equation at a prime with invertible slope. -/
theorem solve_residue {p : ℕ} (hp : p.Prime) (a b c : ℕ) (ha : ¬p ∣ a) :
    ∃ t : ℕ, a*t+b ≡ c [MOD p] := by
  let _ : Fact p.Prime := ⟨hp⟩
  let x : ZMod p := ((c : ZMod p)-b)/a
  refine ⟨x.val, (ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
  have hn : (a : ZMod p) ≠ 0 := fun e => ha ((ZMod.natCast_eq_zero_iff _ _).mp e)
  push_cast
  rw [ZMod.natCast_zmod_val]
  dsimp [x]
  field_simp
  ring

/-- At a prime exceeding the number of forms, one residue avoids all their
zeros if the slopes are nonzero modulo that prime. -/
theorem avoid_large (F : Finset (ℕ × ℕ)) {p : ℕ} (hp : p.Prime) (hcard : F.card < p)
    (ha : ∀ f ∈ F, ¬ p ∣ f.1) : ∃ t : ℕ, ∀ f ∈ F, ¬p ∣ f.1*t+f.2 := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let bad := F.image fun f => -(f.2 : ZMod p) / (f.1 : ZMod p)
  have hlt : bad.card < Fintype.card (ZMod p) := by
    rw [ZMod.card]
    exact lt_of_le_of_lt Finset.card_image_le hcard
  obtain ⟨x,hx⟩ : ∃ x : ZMod p, x ∉ bad := by
    by_contra! cover
    have all : bad = Finset.univ := Finset.eq_univ_of_forall cover
    simp [all] at hlt
  refine ⟨x.val,fun f hf hd => hx (Finset.mem_image.mpr ⟨f,hf,?_⟩)⟩
  have e := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at e
  rw [ZMod.natCast_zmod_val] at e
  apply (div_eq_iff (fun h => ha f hf ((ZMod.natCast_eq_zero_iff _ _).mp h))).mpr
  linear_combination -e

/-- Forcing a finite set of offsets to be composite preserves admissibility.
A forbidden offset cannot be the exact integer root of a prescribed form
after translating the variable by that offset. -/
theorem block_gaps (F : Finset (ℕ × ℕ)) (G : Finset ℕ)
    (loc : ∀ p : ℕ, p.Prime → ∃ z : ℕ, ∀ f ∈ F, ¬p ∣ f.1*z+f.2)
    (hgap : ∀ h ∈ G, ∀ f ∈ F, f.2 ≠ f.1*h) :
    ∃ A B : ℕ, 0 < A ∧
      (∀ p : ℕ, p.Prime → ∃ t : ℕ, ∀ f ∈ F, ¬p ∣ f.1*(A*t+B)+f.2) ∧
      ∀ h ∈ G, ∀ t : ℕ, ¬ (A*t+B+h).Prime := by
  classical
  induction G using Finset.induction_on with
  | empty => exact ⟨1,0,by decide,by simpa using loc,by simp⟩
  | @insert h G hf ih =>
    obtain ⟨A,B,hA,hloc,hblocked⟩ := ih (fun g hg => hgap g (Finset.mem_insert_of_mem hg))
    let U := ∑ f ∈ F, (f.2 + f.1*h)
    obtain ⟨r,hr,hrp⟩ := Nat.exists_infinite_primes (A+U+2)
    have hAr : A < r := by omega
    have hrA : ¬r ∣ A := Nat.not_dvd_of_pos_of_lt hA hAr
    obtain ⟨s0,hs0⟩ := solve_residue hrp A (B+h) 0 hrA
    let s := s0+2*r
    have hs : A*s+B+h ≡ 0 [MOD r] := by
      have eq : A*s+B+h = A*s0+(B+h)+(2*A)*r := by dsimp [s]; ring
      rw [eq]
      simpa using hs0
    have hlarge : r < A*s+B+h := by
      have : 2*r ≤ s := by dsimp [s]; omega
      have ha := Nat.mul_le_mul_right s (show 1 ≤ A by omega)
      simp only [one_mul] at ha
      omega
    refine ⟨A*r,A*s+B,Nat.mul_pos hA hrp.pos,?_,?_⟩
    · intro p hp
      by_cases eq : p = r
      · subst p
        refine ⟨0,fun f hf' hd => ?_⟩
        simp only [mul_zero,zero_add] at hd
        have z1 := Nat.modEq_zero_iff_dvd.mpr hd
        have z2 := hs.mul_left f.1
        have he : f.2 ≡ f.1*h [MOD r] := by
          apply Nat.ModEq.add_left_cancel' (f.1*(A*s+B))
          calc
            f.1*(A*s+B)+f.2 ≡ 0 [MOD r] := z1
            _ ≡ f.1*(A*s+B)+f.1*h [MOD r] := by simpa [mul_add] using z2.symm
        have hb : f.2+f.1*h ≤ U := Finset.single_le_sum
          (f := fun g : ℕ × ℕ => g.2+g.1*h) (fun _ _ => Nat.zero_le _) hf'
        exact hgap h (Finset.mem_insert_self ..) f hf' (he.eq_of_lt_of_lt (by omega) (by omega))
      · have nd : ¬ p ∣ r := fun hpr => eq ((Nat.prime_dvd_prime_iff_eq hp hrp).mp hpr)
        obtain ⟨v,hv⟩ := hloc p hp
        obtain ⟨t,ht⟩ := solve_residue hp r s v nd
        refine ⟨t,fun f hf' hd => hv f hf' ?_⟩
        have he := (((ht.mul_left A).add_right B).mul_left f.1).add_right f.2
        apply (he.dvd_iff (dvd_refl p)).mp
        convert hd using 1
        ring
    · intro g hg t
      have eqn : A*r*t+(A*s+B)+g = A*(r*t+s)+B+g := by ring
      rcases Finset.mem_insert.mp hg with rfl | hg
      · intro hprime
        have d1 := (Nat.modEq_zero_iff_dvd.mp hs)
        have dr : r ∣ A*r*t+(A*s+B)+g := by
          rw [show A*r*t+(A*s+B)+g = r*(A*t)+(A*s+B+g) by ring]
          exact dvd_add (dvd_mul_right _ _) d1
        have equal := (Nat.prime_dvd_prime_iff_eq hrp hprime).mp dr
        omega
      · rw [eqn]
        exact hblocked g hg (r*t+s)

/-- A strictly increasing finite list with prime entries and no other primes
in its span is a block in the usual nth-prime indexing. -/
theorem indexed_window (u : ℕ → ℕ) (N : ℕ) (hu : StrictMono u)
    (hp : ∀ i ≤ N, (u i).Prime)
    (only : ∀ x, u 0 ≤ x → x ≤ u N → x.Prime → ∃ i ≤ N, u i = x) :
    ∀ i ≤ N, Nat.nth Nat.Prime (Nat.count Nat.Prime (u 0) + i) = u i := by
  have counts (i : ℕ) (hi : i ≤ N) :
      Nat.count Nat.Prime (u i) = Nat.count Nat.Prime (u 0)+i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hle : i ≤ N := by omega
      have hnext : u i+1 ≤ u (i+1) := hu (Nat.lt_succ_self i)
      have gapcount : Nat.count Nat.Prime (u (i+1)) = Nat.count Nat.Prime (u i+1) := by
        apply le_antisymm _ (Nat.count_monotone Nat.Prime hnext)
        by_contra! h
        obtain ⟨x,hx,hxp⟩ := Nat.exists_of_count_lt_count h
        have hx1 := hx.1
        have hx2 := hx.2
        obtain ⟨j,_,rfl⟩ := only x ((hu.monotone (Nat.zero_le i)).trans (by omega))
          (hx2.le.trans (hu.monotone hi)) hxp
        have lo : i < j := hu.lt_iff_lt.mp (by omega)
        have up : j < i+1 := hu.lt_iff_lt.mp hx.2
        omega
      rw [gapcount, Nat.count_succ, if_pos (hp i hle), ih hle]
      omega
  intro i hi
  rw [← counts i hi]
  exact Nat.nth_count (hp i hi)

theorem tail_window (n : ℕ) (u : ℕ → ℕ) (hu : StrictMono u)
    (hp : ∀ i ≤ 2*n, (u i).Prime)
    (only : ∀ x, u 0 ≤ x → x ≤ u (2*n) → x.Prime → ∃ i ≤ 2*n, u i = x)
    (all : ∀ i ≤ 2*n, ∀ j ≤ n, (∑ k ∈ Finset.range (2*j+1), u (i+k)).Prime) :
    ∃ m, 2*n ≤ m ∧ ∀ j ≤ n, (OMA.S_oeis_a187762.tailSum m (2*j+1)).Prime := by
  let b := Nat.count Nat.Prime (u 0)
  obtain eqs := indexed_window u (2*n) hu hp only
  refine ⟨b+2*n, by omega, ?_⟩
  intro j hj
  have eq : OMA.S_oeis_a187762.tailSum (b+2*n) (2*j+1) =
      ∑ k ∈ Finset.range (2*j+1), u (2*n-2*j+k) := by
    unfold OMA.S_oeis_a187762.tailSum
    rw [← Finset.sum_range_reflect (fun k => u (2*n-2*j+k)) (2*j+1)]
    apply Finset.sum_congr rfl
    intro t ht
    have ht' := Finset.mem_range.mp ht
    rw [show b+2*n-t = b+(2*n-t) by omega, eqs (2*n-t) (by omega)]
    congr 1
    omega
  rw [eq]
  exact all _ (by omega) j hj

/-- Admissibility at individual primes gives one arbitrarily large translate
avoiding every prime in a prescribed finite set at once. -/
theorem simultaneous_rough (F : Finset (ℕ × ℕ)) (A B : ℕ)
    (loc : ∀ p : ℕ, p.Prime → ∃ t : ℕ, ∀ f ∈ F, ¬p ∣ f.1*(A*t+B)+f.2)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (K : ℕ) :
    ∃ t ≥ K, ∀ p ∈ P, ∀ f ∈ F, ¬ p ∣ f.1*(A*t+B)+f.2 := by
  classical
  let root (p : ℕ) := if hp : p.Prime then (loc p hp).choose else 0
  have hrt {p : ℕ} (hp : p.Prime) {f : ℕ × ℕ} (hf : f ∈ F) :
      ¬ p ∣ f.1*(A*(root p)+B)+f.2 := by
    simpa [root,hp] using (loc p hp).choose_spec f hf
  have cop : Set.Pairwise (P : Set ℕ) Nat.Coprime := by
    intro p hp q hq ne
    exact (Nat.coprime_primes (hP p hp) (hP q hq)).mpr ne
  obtain ⟨s,hs⟩ := Nat.chineseRemainderOfFinset root (fun p => p) P (fun p hp => (hP p hp).ne_zero) cop
  let D := ∏ p ∈ P, p
  have posD : 0 < D := Finset.prod_pos fun p hp => (hP p hp).pos
  refine ⟨D*K+s,by have := Nat.mul_le_mul_right K (show 1 ≤ D by omega); simpa using le_trans this (Nat.le_add_right _ _),?_⟩
  intro p hpm f hf hdiv
  have divD : p ∣ D := Finset.dvd_prod_of_mem _ hpm
  have mc : D*K+s ≡ root p [MOD p] := by
    simpa using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left divD K)).add (hs p hpm)
  have eq := (((mc.mul_left A).add_right B).mul_left f.1).add_right f.2
  exact hrt (hP p hpm) hf ((eq.dvd_iff (dvd_refl p)).mp hdiv)

/- The local construction, the prime-values implication, the finite sieves,
and the passage from a prime specialization to the original chain. -/
set_option maxHeartbeats 5000000 in
theorem reduction_facts :
    H1 ∧ ((∀ F : Finset (ℕ × ℕ),
  (∀ f ∈ F, 0 < f.1) →
  (∀ p : ℕ, p.Prime → ∃ x : ℕ, ∀ f ∈ F, ¬p ∣ f.1*x+f.2) →
  ∀ K : ℕ, ∃ x ≥ K, ∀ f ∈ F, (f.1*x+f.2).Prime) → H2) ∧
    (∀ n cutoff lower : ℕ,
    let W := ((2*n+1)*(n+1)+3).factorial
    let slot (i : ℕ) := W*(i+1)+2*(i%2)
    let F : Finset (ℕ × ℕ) :=
      ((Finset.range (2*n+1)) ×ˢ (Finset.range (n+1))).image fun ij =>
        (2*ij.2+1, ∑ k ∈ Finset.range (2*ij.2+1), slot (ij.1+k))
    let G := (Finset.Icc (slot 0) (slot (2*n))).filter fun h =>
      h ∉ (Finset.range (2*n+1)).image slot
    ∃ A B t : ℕ, 0 < A ∧ lower ≤ A*t+B ∧
      (∀ h ∈ G, ¬ (A*t+B+h).Prime) ∧
      ∀ f ∈ F, ∀ p ≤ cutoff, p.Prime → ¬p ∣ f.1*(A*t+B)+f.2) ∧
    (H1 → H2 → ∀ n : ℕ, ∃ m : ℕ, 2*n ≤ m ∧
      ∀ j ≤ n, (OMA.S_oeis_a187762.tailSum m (2*j+1)).Prime) := by
  classical

  let slot (W i : ℕ) := W*(i+1)+2*(i%2)

  let intervalForm (W i j : ℕ) : ℕ × ℕ :=
    (2*j+1, ∑ t ∈ Finset.range (2*j+1), slot W (i+t))

  have odd_interval_sum (W i j : ℕ) :
      (intervalForm W i j).2 + 1 = (2*j+1)*(W*(i+j+1)+1)+2*(i%2) := by
    unfold intervalForm
    simp only
    induction j with
    | zero => simp [slot]; ring
    | succ j ih =>
      rw [show 2*(j+1)+1 = ((2*j+1)+1)+1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ]
      have pair : ((i+(2*j+1))%2) + ((i+(2*j+2))%2) = 1 := by omega
      dsimp only [slot] at ih ⊢
      nlinarith [ih, pair]

  have slot_strict {W : ℕ} (hW : 3 ≤ W) : StrictMono (slot W) := by
    apply strictMono_nat_of_lt_succ
    intro i
    dsimp [slot]
    nlinarith [Nat.mod_lt i (by decide : 0 < 2), Nat.zero_le ((i+1)%2)]

  /- For an odd length at least three, the average of the offsets is not
  an integer. This prevents gap blocking from making an interval sum composite. -/
  have avoids_means (W i j h : ℕ) (hj : 0 < j) :
      (intervalForm W i j).2 ≠ (intervalForm W i j).1*h := by
    intro eq
    have e := odd_interval_sum W i j
    rw [eq] at e
    change (2*j+1)*h+1 = (2*j+1)*(W*(i+j+1)+1)+2*(i%2) at e
    have md := congrArg (fun x : ℕ => x % (2*j+1)) e
    have hv : 2*(i%2) < 2*j+1 := by omega
    simp only [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (show 1 < 2*j+1 by omega),
      Nat.mod_eq_of_lt hv] at md
    omega

  have small_prime_avoids {p W : ℕ} (hp : p.Prime) (hd : p ∣ W) (i j : ℕ) :
      ¬p ∣ (intervalForm W i j).1 * (p-1) + (intervalForm W i j).2 := by
    intro bad
    let L := 2*j+1
    let S := (intervalForm W i j).2
    change p ∣ L*(p-1)+S at bad
    have sm := odd_interval_sum W i j
    change S+1 = L*(W*(i+j+1)+1)+2*(i%2) at sm
    have eq : (L*(p-1)+S)+1 = L*p + W*(L*(i+j+1)) + 2*(i%2) := by
      have z := Nat.sub_add_cancel (show 1 ≤ p by have := hp.two_le; omega)
      have aux : L*(p-1) + L = L*p := by simpa only [Nat.mul_add,Nat.mul_one] using congrArg (L*·) z
      nlinarith [sm,aux]
    have mod : 2*(i%2) ≡ 1 [MOD p] := by
      have b0 := Nat.modEq_zero_iff_dvd.mpr bad
      have Z : p ∣ L*p + W*(L*(i+j+1)) := dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left hd _)
      have c0 := (Nat.modEq_zero_iff_dvd.mpr Z).add_right (2*(i%2))
      calc
        _ ≡ L*p+W*(L*(i+j+1))+2*(i%2) [MOD p] := by simpa using c0.symm
        _ = (L*(p-1)+S)+1 := eq.symm
        _ ≡ 1 [MOD p] := by simpa using b0.add_right 1
    rcases Nat.mod_two_eq_zero_or_one i with h | h
    · simp [h,Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt] at mod
    · have he : 2 ≡ 1 [MOD p] := by simpa [h] using mod
      have c := Nat.ModEq.add_left_cancel' 1 (a := 1) (b := 0) (by simpa using he : 1+1 ≡ 1+0 [MOD p])
      exact hp.not_dvd_one (Nat.modEq_zero_iff_dvd.mp c)

  let forms (W n : ℕ) : Finset (ℕ × ℕ) :=
    ((Finset.range (2*n+1)) ×ˢ (Finset.range (n+1))).image fun ij => intervalForm W ij.1 ij.2

  let spacing (n : ℕ) := ((2*n+1)*(n+1)+3).factorial

  let holes (W n : ℕ) : Finset ℕ :=
    (Finset.Icc (slot W 0) (slot W (2*n))).filter fun h =>
      h ∉ (Finset.range (2*n+1)).image (slot W)

  have forms_mem {W n : ℕ} {f : ℕ × ℕ} :
      f ∈ forms W n ↔ ∃ i ≤ 2*n, ∃ j ≤ n, intervalForm W i j = f := by
    constructor
    · rintro h
      obtain ⟨⟨i,j⟩, hm,eq⟩ := Finset.mem_image.mp h
      obtain ⟨h1,h2⟩ := Finset.mem_product.mp hm
      exact ⟨i,by simpa [Nat.lt_succ_iff] using h1,j,by simpa [Nat.lt_succ_iff] using h2,eq⟩
    · rintro ⟨i,hi,j,hj,rfl⟩
      exact Finset.mem_image.mpr ⟨(i,j), Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩,rfl⟩

  let goodProgression (W n A B : ℕ) : Prop :=
    ∀ p : ℕ, p.Prime → ∃ t : ℕ, ∀ f ∈ forms W n, ¬p ∣ f.1*(A*t+B)+f.2

  have templates (n : ℕ) :
      ∃ A B : ℕ, 0 < A ∧ goodProgression (spacing n) n A B ∧
        ∀ h ∈ holes (spacing n) n, ∀ t : ℕ, ¬ (A*t+B+h).Prime := by
    let M := (2*n+1)*(n+1)+3
    let W := spacing n
    let F := forms W n
    have loc (p : ℕ) (hp : p.Prime) : ∃ z : ℕ, ∀ f ∈ F, ¬p ∣ f.1*z+f.2 := by
      by_cases h : p ≤ M
      · have d : p ∣ W := Nat.dvd_factorial hp.pos h
        refine ⟨p-1,?_⟩
        intro f hf
        obtain ⟨i,_,j,_,rfl⟩ := forms_mem.mp hf
        exact small_prime_avoids hp d i j
      · have size : F.card ≤ (2*n+1)*(n+1) := by
          dsimp only [F,forms]
          exact Finset.card_image_le.trans (by simp)
        apply avoid_large F hp (by dsimp [M] at h; omega)
        intro f hf
        obtain ⟨i,_,j,hj,rfl⟩ := forms_mem.mp hf
        change ¬p ∣ 2*j+1
        have hc : 2*n+1 ≤ (2*n+1)*(n+1) := Nat.le_mul_of_pos_right _ (by omega)
        apply Nat.not_dvd_of_pos_of_lt (by omega)
        dsimp [M] at h
        omega
    apply block_gaps F (holes W n) loc
    intro h hh f hf
    obtain ⟨_,hnot⟩ := Finset.mem_filter.mp hh
    obtain ⟨i,hi,j,_,rfl⟩ := forms_mem.mp hf
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · intro e
      have s : slot W i = h := by simpa [intervalForm] using e
      exact hnot (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),s⟩)
    · exact avoids_means W i j h hj

  have spacing_three (n : ℕ) : 3 ≤ spacing n := by
    exact le_trans (by omega : 3 ≤ (2*n+1)*(n+1)+3) (Nat.self_le_factorial _)

  have specialize (n W A B t : ℕ) (hW : 3 ≤ W)
      (hF : ∀ f ∈ forms W n, (f.1*(A*t+B)+f.2).Prime)
      (hG : ∀ h ∈ holes W n, ¬ (A*t+B+h).Prime) :
      ∃ m, 2*n ≤ m ∧ ∀ j ≤ n, (OMA.S_oeis_a187762.tailSum m (2*j+1)).Prime := by
    let z := A*t+B
    let u (i : ℕ) := z+slot W i
    have hsum (i : ℕ) (hi : i ≤ 2*n) (j : ℕ) (hj : j ≤ n) :
        (∑ k ∈ Finset.range (2*j+1), u (i+k)).Prime := by
      have v := hF (intervalForm W i j) (forms_mem.mpr ⟨i,hi,j,hj,rfl⟩)
      simpa [u,z,intervalForm,Finset.sum_add_distrib] using v
    apply tail_window n u (fun i j h => Nat.add_lt_add_left (slot_strict hW h) z) _ _ hsum
    · intro i hi
      simpa using hsum i hi 0 (by omega)
    · intro x hx0 hxN hxp
      by_contra! none
      have hz : z ≤ x := by dsimp [u] at hx0; omega
      have he : z+(x-z)=x := by omega
      have inG : x-z ∈ holes W n := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_Icc.mpr ⟨?_,?_⟩,?_⟩
        · dsimp [u] at hx0; omega
        · dsimp [u] at hxN; omega
        · rintro hi
          obtain ⟨i,hii,eqi⟩ := Finset.mem_image.mp hi
          exact none i (by have := Finset.mem_range.mp hii; omega) (by dsimp [u]; omega)
      apply hG (x-z) inG
      change (z+(x-z)).Prime
      rw [he]
      exact hxp

  have rough_windows (n cutoff lower : ℕ) :
      ∃ A B t : ℕ, 0 < A ∧ lower ≤ A*t+B ∧
        (∀ h ∈ holes (spacing n) n, ¬ (A*t+B+h).Prime) ∧
        ∀ f ∈ forms (spacing n) n, ∀ p ≤ cutoff, p.Prime → ¬p ∣ f.1*(A*t+B)+f.2 := by
    classical
    obtain ⟨A,B,hA,hloc,hg⟩ := templates n
    let P := (Finset.range (cutoff+1)).filter Nat.Prime
    obtain ⟨t,ht,hs⟩ := simultaneous_rough _ A B hloc P (fun _ h => (Finset.mem_filter.mp h).2) lower
    refine ⟨A,B,t,hA,?_,fun h hh => hg h hh t,?_⟩
    · have := Nat.mul_le_mul_right t (show 1 ≤ A by omega)
      simp only [one_mul] at this
      omega
    · intro f hf p hp hp'
      exact hs p (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hp'⟩) f hf

  /- The usual one-variable prime-values assertion for admissible positive
  linear forms with natural coefficients. -/
  let dicksonNat : Prop := ∀ F : Finset (ℕ × ℕ),
    (∀ f ∈ F, 0 < f.1) →
    (∀ p : ℕ, p.Prime → ∃ x : ℕ, ∀ f ∈ F, ¬p ∣ f.1*x+f.2) →
    ∀ K : ℕ, ∃ x ≥ K, ∀ f ∈ F, (f.1*x+f.2).Prime

  have linear_specialization (D : dicksonNat) (n W A B K : ℕ) (hA : 0 < A)
      (loc : goodProgression W n A B) :
      ∃ t ≥ K, ∀ f ∈ forms W n, (f.1*(A*t+B)+f.2).Prime := by
    let F := forms W n
    let shift (f : ℕ × ℕ) : ℕ × ℕ := (f.1*A,f.1*B+f.2)
    have pos (g : ℕ × ℕ) (hg : g ∈ F.image shift) : 0 < g.1 := by
      obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hg
      obtain ⟨i,_,j,_,rfl⟩ := forms_mem.mp hf
      exact Nat.mul_pos (by dsimp [intervalForm]; omega) hA
    have local_ok (p : ℕ) (hp : p.Prime) :
        ∃ x : ℕ, ∀ g ∈ F.image shift, ¬p ∣ g.1*x+g.2 := by
      obtain ⟨x,hx⟩ := loc p hp
      refine ⟨x,?_⟩
      intro g hg
      obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hg
      simpa [shift, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc] using hx f hf
    obtain ⟨x,hx,hprime⟩ := D (F.image shift) pos local_ok K
    refine ⟨x,hx,?_⟩
    intro f hf
    have h := hprime (shift f) (Finset.mem_image_of_mem shift hf)
    simpa [shift, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc] using h

  refine ⟨?_, ?_, ?_, ?_⟩
  · exact fun n => templates n
  · intro D
    exact fun n A B hA loc => by
      obtain ⟨t,_,h⟩ := linear_specialization D n (spacing n) A B 0 hA loc
      exact ⟨t,h⟩
  · exact rough_windows
  · intro built realized n
    obtain ⟨A,B,hA,loc,blocked⟩ := built n
    obtain ⟨t,hprime⟩ := realized n A B hA loc
    exact specialize n (spacing n) A B t (spacing_three n) hprime (fun h hh => blocked h hh t)

/-- The local construction needs no conjecture. -/
theorem admissible_progressions : H1 := reduction_facts.1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a187762.main := reduction_facts.2.2.2

end OMA.R_oeis_a187762_R1
