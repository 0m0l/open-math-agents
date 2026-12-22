import OMAStatements.S_mo_290565

/-!
# Long increasing chains of quadratic residues

Ryan Alweiss, MathOverflow 290565. Brean0's written argument in PR #146176
establishes the infinite limsup for squares by packing rational centers.
The Lean proof by AndrewG179 (PR #212033) certifies a fixed improvement
over 2 using a numerical list of blocks. A related finite certificate occurs
in AgenticEdge-CA's PR #191087.

Here a packing with prime denominators replaces numerical certificates.
At any fixed denominator q, multiplication by an earlier denominator r
permutes the nonzero residues, bounding the number of discarded numerators.
We construct strictly increasing chains for every quadratic with integer
coefficients and nonzero leading coefficient.

Source: https://mathoverflow.net/questions/290565
Written argument for squares:
https://github.com/Brean0/open-math-agents/blob/05d72c52f718da4d65b7cc5a83b506a8d59656bf/research/mo-290565/README.md
-/

namespace OMA.S_mo_290565
open Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c4e8f756cdd05271df911be0159104beca09625b/proofs/mo-497154.lean#L186-L205 (via LTS Wiki)
private lemma exists_finset_primes_sum_ge (B : ℝ) :
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime) ∧ B ≤ ∑ p ∈ S, (1 : ℝ) / (p : ℝ) := by
  by_contra hall
  push Not at hall
  have hsum : Summable (fun p : Nat.Primes => (1 : ℝ) / (p : ℕ)) := by
    apply summable_of_sum_le (c := max B 0)
    · intro p; positivity
    · intro F
      let S : Finset ℕ := F.image (fun p : Nat.Primes => (p : ℕ))
      have hS_prime : ∀ p ∈ S, p.Prime := by
        intro p hp
        obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
        exact q.2
      have heq : ∑ p ∈ F, (1 : ℝ) / (p : ℕ) = ∑ p ∈ S, (1 : ℝ) / (p : ℝ) := by
        rw [Finset.sum_image]
        intro a _ b _ hab
        exact Subtype.ext hab
      rw [heq]
      exact le_trans (le_of_lt (hall S hS_prime)) (le_max_left B 0)
  exact Nat.Primes.not_summable_one_div hsum

theorem primes_slice (R : ℝ) (hR : 0 < R) (L : ℕ) :
    ∃ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧ L ≤ q) ∧ R ≤ ∑ q ∈ S, (1:ℝ)/q ∧
      (∑ q ∈ S, (1:ℝ)/q) ≤ R+1 := by
  classical
  obtain ⟨A,hA,hbig⟩ := exists_finset_primes_sum_ge (R+L)
  let T := A.filter (L ≤ ·)
  have small : (∑ q ∈ A.filter (fun q => ¬ L ≤ q), (1:ℝ)/q) ≤ L := by
    have sub : A.filter (fun q => ¬ L ≤ q) ⊆ range L := fun q h =>
      mem_range.mpr (lt_of_not_ge (mem_filter.mp h).2)
    calc
      _ ≤ ∑ _q ∈ A.filter (fun q => ¬ L ≤ q), (1:ℝ) := by
        refine sum_le_sum fun i hi => div_le_self zero_le_one ?_
        exact_mod_cast (hA i (mem_filter.mp hi).1).one_le
      _ ≤ _ := by simpa using (show ((A.filter (fun q => ¬ L ≤ q)).card : ℝ) ≤ (range L).card by
                    exact_mod_cast card_le_card sub)
  have ht : R ≤ ∑ q ∈ T, (1:ℝ)/q := by
    rw [← sum_filter_add_sum_filter_not A (L ≤ ·)] at hbig
    unfold T; linarith
  let F := T.powerset.filter fun (S : Finset ℕ) => R ≤ ∑ q ∈ S, (1:ℝ)/q
  obtain ⟨S,hS,hmin⟩ := F.exists_min_image card ⟨T, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),ht⟩⟩
  obtain ⟨hsub,hR'⟩ := mem_filter.mp hS
  have hm (q) (hq : q ∈ S) := mem_filter.mp (show q ∈ T from mem_powerset.mp hsub hq)
  refine ⟨S,fun i hi => ⟨hA _ (hm i hi).1,(hm i hi).2⟩,hR',?_⟩
  obtain ⟨q,hq⟩ : S.Nonempty := nonempty_iff_ne_empty.mpr fun h => by rw [h, sum_empty] at hR'; exact hR.not_ge hR'
  rw [← add_sum_erase _ _ hq]
  have hlt : (∑ i ∈ S.erase q, (1:ℝ)/i) < R := by
    by_contra! he
    exact (card_erase_lt_of_mem hq).not_ge (hmin _ (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset q S).trans (mem_powerset.mp hsub)),he⟩))
  have hle := div_le_self (zero_le_one : (0:ℝ) ≤ 1)
    (show 1 ≤ (q:ℝ) by exact_mod_cast (hA _ (hm q hq).1).one_le)
  linarith

theorem big_modulus (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime ∧ 8 ≤ q) (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ ∀ q ∈ S, q^2 ∣ p-1 := by
  have hp : ∏ q ∈ S, q^2 ≠ 0 := prod_ne_zero_iff.mpr fun q h => pow_ne_zero _ (hS q h).1.ne_zero
  obtain ⟨p,hp',hn,he⟩ := Nat.exists_prime_gt_modEq_one N hp
  exact ⟨p,hp',hn,fun q h => dvd_trans (dvd_prod_of_mem (fun i => i^2) h)
    ((Nat.modEq_iff_dvd' hp'.one_le).mp he.symm)⟩

section Packing

private def nearZero (K q r : ℕ) : Finset (ZMod q) :=
  let J := Icc 1 (q/(K^2*r))
  (J.image fun i : ℕ => (i : ZMod q)) ∪ (J.image fun i : ℕ => -(i : ZMod q))

private def excluded (K q r : ℕ) :=
  (Ico 1 q).filter fun i : ℕ => (i : ZMod q) * r ∈ nearZero K q r

private def chosen (S : Finset ℕ) (D K q : ℕ) :=
  Icc 1 (q/(4*D)) \ ((S.filter (· < q)).biUnion (excluded K q))

variable {S : Finset ℕ} {D K q r i j : ℕ}

private lemma nonzero_mod (hi : 0 < i) (hi' : i < q) : (i : ZMod q) ≠ 0 := by
  intro h
  have := congrArg ZMod.val h
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt hi',ZMod.val_zero] at this
  omega

private lemma discarded (hq : q.Prime) (hr : 0 < r) (hrq : r < q) :
    (excluded K q r).card ≤ 2*(q/(K^2*r)) := by
  let _ : Fact q.Prime := ⟨hq⟩
  have hinj : Set.InjOn (fun i : ℕ => (i : ZMod q)*r) ↑(excluded K q r) := by
    intro i hi j hj h
    have he := congrArg ZMod.val (mul_right_cancel₀ (nonzero_mod hr hrq) h)
    rwa [ZMod.val_natCast,ZMod.val_natCast,
      Nat.mod_eq_of_lt (mem_Ico.mp (mem_filter.mp hi).1).2,
      Nat.mod_eq_of_lt (mem_Ico.mp (mem_filter.mp hj).1).2] at he
  refine (card_le_card_of_injOn _ (fun i hi => (mem_filter.mp hi).2) hinj).trans ?_
  unfold nearZero
  refine (card_union_le _ _).trans ?_
  rw [two_mul]
  apply Nat.add_le_add <;> exact card_image_le.trans (by simp)

private lemma many (hD : 0 < D) (hK : 0 < K)
    (hS : ∀ q ∈ S, q.Prime ∧ 8*D ≤ q) (hq : q ∈ S)
    (hH : (∑ r ∈ S, (1:ℝ)/r) ≤ (K:ℝ)^2/(32*D)) :
    (q:ℝ)/(16*D) ≤ (chosen S D K q).card := by
  let T := S.filter (· < q)
  let B := T.biUnion (excluded K q)
  have hB : (B.card : ℝ) ≤ 2*q/(K:ℝ)^2 * ∑ r ∈ S, (1:ℝ)/r := by
    calc
      _ ≤ ∑ r ∈ T, ((excluded K q r).card:ℝ) := by
        exact_mod_cast card_biUnion_le (s := T) (t := excluded K q)
      _ ≤ ∑ r ∈ T, (2*q/(K:ℝ)^2) * (1/r) := by
        refine sum_le_sum fun r hr => ?_
        obtain ⟨hr,hrq⟩ := mem_filter.mp hr
        have he := discarded (K:=K) (hS q hq).1 (hS r hr).1.pos hrq
        apply le_trans (Nat.cast_le.mpr he)
        rw [Nat.cast_mul,Nat.cast_ofNat]
        apply le_trans (mul_le_mul_of_nonneg_left (Nat.cast_div_le (m:=q) (n:=K^2*r))
          (by norm_num : (0:ℝ) ≤ 2))
        push_cast
        exact le_of_eq (by ring)
      _ ≤ _ := by
        rw [mul_sum]
        exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
  have hb : (B.card:ℝ) ≤ q/(16*D:ℝ) := by
    refine hB.trans ((mul_le_mul_of_nonneg_left hH (by positivity)).trans ?_)
    field_simp
    linarith
  have he : q/(4*D) ≤ (chosen S D K q).card + B.card := by
    change _ ≤ (Icc 1 (q/(4*D)) \ B).card + B.card
    rw [card_sdiff_add_card]
    simpa using card_le_card (subset_union_left (s₁:=Icc 1 (q/(4*D))) (s₂:=B))
  have hx : (q:ℝ) ≤ (4*D:ℝ)*((chosen S D K q).card+(B.card:ℝ)+1) := by
    exact_mod_cast (show q ≤ 4*D*((chosen S D K q).card+B.card+1) by
      have hh := Nat.div_add_mod q (4*D)
      nlinarith [Nat.mod_lt q (show 0 < 4*D by positivity),
        Nat.mul_le_mul_left (4*D) he])
  have h0 : (0:ℝ)<D := by positivity
  rw [le_div_iff₀ (by positivity)] at hb
  rw [div_le_iff₀ (by positivity)]
  linarith [show 8*(D:ℝ) ≤ q by exact_mod_cast (hS q hq).2]


private lemma chosen_bounds (hD : 0 < D) (hi : i ∈ chosen S D K q) :
    0 < i ∧ i < q ∧ (i:ℝ)/q ≤ 1/(4*D:ℝ) := by
  obtain ⟨hi,h⟩ := mem_Icc.mp (mem_sdiff.mp hi).1
  have hiq := (Nat.le_div_iff_mul_le (by positivity)).mp h
  have hlt : i < q := by nlinarith
  have hq : 0 < q := by omega
  refine ⟨hi,hlt,?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast hiq

private noncomputable def gap (K q : ℕ) := 1/((K:ℝ)^2*q^2)

/-- No numerator j over an earlier denominator can be close.
The excluded residues detect either sign of the cross product. -/
private lemma apart (hD : 0 < D) (hK : 0 < K) (hq : q.Prime)
    (hr : r ∈ S) (hr' : 0 < r) (hrq : r < q) (hi : i ∈ chosen S D K q) (j : ℕ) :
    gap K r < |(i:ℝ)/q - (j:ℝ)/r| := by
  let _ : Fact q.Prime := ⟨hq⟩
  obtain ⟨hi0,hiq,-⟩ := chosen_bounds hD hi
  have hq' := hq.pos
  have h : (i:ZMod q)*r ∉ nearZero K q r := by
    intro bad
    exact (mem_sdiff.mp hi).2 (mem_biUnion.mpr ⟨r,mem_filter.mpr ⟨hr,hrq⟩,
      mem_filter.mpr ⟨mem_Ico.mpr ⟨hi0,hiq⟩,bad⟩⟩)
  have hdist : (q:ℝ) < |(i:ℝ)*r-j*q| * ((K:ℝ)^2*r) := by
    rcases lt_trichotomy (j*q) (i*r) with hj | hj | hj
    · have hh : q/(K^2*r) < i*r-j*q := by
        by_contra! he
        apply h
        refine mem_union.mpr (Or.inl (mem_image.mpr ⟨i*r-j*q,mem_Icc.mpr ⟨by omega,he⟩,?_⟩))
        rw [Nat.cast_sub hj.le]
        simp
      have hh' := (Nat.div_lt_iff_lt_mul (by positivity)).mp hh
      rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hj.le))]
      have hz : (q:ℝ) < ((i*r-j*q:ℕ):ℝ) * ((K:ℝ)^2*r) := by exact_mod_cast hh'
      rwa [Nat.cast_sub hj.le,Nat.cast_mul,Nat.cast_mul] at hz
    · have hh := congrArg (fun a : ℕ => (a:ZMod q)) hj
      simp only [Nat.cast_mul,ZMod.natCast_self,mul_zero] at hh
      exact (mul_ne_zero (nonzero_mod hi0 hiq) (nonzero_mod hr' hrq) hh.symm).elim
    · have hh : q/(K^2*r) < j*q-i*r := by
        by_contra! he
        apply h
        refine mem_union.mpr (Or.inr (mem_image.mpr ⟨j*q-i*r,mem_Icc.mpr ⟨by omega,he⟩,?_⟩))
        rw [Nat.cast_sub hj.le]
        simp
      have hh' := (Nat.div_lt_iff_lt_mul (by positivity)).mp hh
      rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hj.le))]
      have hz : (q:ℝ) < ((j*q-i*r:ℕ):ℝ) * ((K:ℝ)^2*r) := by exact_mod_cast hh'
      rwa [Nat.cast_sub hj.le,Nat.cast_mul,Nat.cast_mul] at hz
  rw [gap,div_sub_div _ _ (by positivity) (by positivity),mul_comm (q:ℝ) j,abs_div,abs_of_pos (by positivity : (0:ℝ)<q*r)]
  field_simp
  rw [mul_comm (i:ℝ) r] at hdist
  linarith only [hdist]

private lemma separated (hD : 0 < D) (hK : 2 ≤ K)
    (hS : ∀ q ∈ S, q.Prime ∧ 8*D ≤ q) (hq : q ∈ S) (hr : r ∈ S)
    (hi : i ∈ chosen S D K q) (hj : j ∈ chosen S D K r)
    (hne : q ≠ r ∨ i ≠ j) : gap K q < |(i:ℝ)/q - (j:ℝ)/r| := by
  have hq' := (hS _ hq).1.pos
  have hr' := (hS _ hr).1.pos
  rcases lt_trichotomy q r with h|rfl|h
  · rw [abs_sub_comm]
    exact apart hD (by omega) (hS _ hr).1 hq hq' h hj _
  · have hh := hne.resolve_left (not_not.mpr rfl)
    have he : (1:ℝ) ≤ |(i:ℝ) - j| := by
      cases lt_or_gt_of_ne hh with
      | inl h => exact le_abs.mpr (Or.inr (by have : (i:ℝ)+1 ≤ j := (by exact_mod_cast h); linarith))
      | inr h => exact le_abs.mpr (Or.inl (by have : (j:ℝ)+1 ≤ i := (by exact_mod_cast h); linarith))
    rw [gap,← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ)<q)]
    have hK' : (2:ℝ) ≤ K := by exact_mod_cast hK
    have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq'
    field_simp
    nlinarith [show (4:ℝ) ≤ K^2 * q * |(i:ℝ)-j| by
      calc
        _ = 2^2 * (1:ℝ) * 1 := by norm_num
        _ ≤ _ := by gcongr]
  · refine lt_of_le_of_lt ?_ (apart hD (by omega) (hS _ hq).1 hr hr' h hi j)
    unfold gap
    gcongr

end Packing

section Blocks
variable {a b c D K p q i t : ℕ}

private noncomputable def blockSize (p D K q : ℕ) :=
  ⌈Real.sqrt p / (4*D*K*q^2)⌉₊

private def arg (p q i t : ℕ) := 1 + ((p-1)/q^2)*i*q + q*t

private noncomputable def curve (a D : ℕ) (u : ℝ) := D*u - a*u^2

private noncomputable def inc (a D : ℕ) (u v : ℝ) := (D-2*a*u)*v + a*v^2

private lemma gap_le (hK : 2 ≤ K) (hq : 0 < q) : gap K q ≤ 1/4 := by
  have h1 : (2:ℝ) ≤ K := by exact_mod_cast hK
  have h2 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hc : (4:ℝ) ≤ (K:ℝ)^2*q^2 := by
    calc
      _ = (2:ℝ)^2*1^2 := by norm_num
      _ ≤ _ := by gcongr
  unfold gap
  exact one_div_le_one_div_of_le (by norm_num) hc

private lemma short_offset (hD : 0 < D) (hK : 2 ≤ K) (hq : 0 < q)
    (hp : 2 ≤ p) (ht : t < blockSize p D K q) :
    2*D*((q:ℝ)*t)^2 < (p-1:ℝ)*gap K q := by
  have hk : 0 < K := by omega
  have h : (t:ℝ) * (4*D*K*q^2:ℝ) < Real.sqrt p :=
    (lt_div_iff₀ (by positivity)).mp (Nat.lt_ceil.mp ht)
  have hh := pow_lt_pow_left₀ h (by positivity) (by decide : (2:ℕ) ≠ 0)
  rw [Real.sq_sqrt (by positivity)] at hh
  have hD' : (1:ℝ) ≤ D := by exact_mod_cast hD
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
  rw [gap,← mul_div_assoc,mul_one,lt_div_iff₀ (by positivity)]
  have hle := mul_le_mul_of_nonneg_left hD'
    (show (0:ℝ) ≤ 16*D*K^2*q^4*t^2 by positivity)
  linarith only [hp',hh,hle]

private lemma remainder (x m p : ℕ) (y : ℝ)
    (h : (x:ℝ) = y + p*m) (h0 : 0 ≤ y) (h1 : y < p) :
    ((x%p:ℕ):ℝ) = y := by
  have hx : p*m ≤ x := by exact_mod_cast (show (p:ℝ)*m ≤ x by linarith)
  have hx' : ((x-p*m:ℕ):ℝ) = y := by rw [Nat.cast_sub hx, Nat.cast_mul]; linarith
  have hy : x-p*m < p := by exact_mod_cast (hx' ▸ h1 : ((x-p*m:ℕ):ℝ) < p)
  calc
    _ = (((x-p*m+p*m)%p:ℕ):ℝ) := by rw [Nat.sub_add_cancel hx]
    _ = _ := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy,hx']

/-- Conversion of the modular calculation to a polynomial with real coefficients. -/
private lemma raw (a b c p q i t : ℕ) (hq : 0 < q) (hp : 1 ≤ p) (hm : q^2 ∣ p-1) :
    let u := (i:ℝ)/q
    let v := (q:ℝ)*t
    let x := arg p q i t
    (x:ℝ) = 1 + (p-1:ℝ)*u + v ∧
    (↑(a*x^2+b*x+c):ℝ) = (a+b+c:ℝ)+(p-1:ℝ)*curve a (2*a+b) u + inc a (2*a+b) u v +
      (p:ℝ)*((a*(((p-1)/q^2)*i^2+2*i*t):ℕ):ℝ) := by
  dsimp only
  let m := (p-1)/q^2
  have he : (p:ℝ)-1 = m*(q:ℝ)^2 := by
    rw [← Nat.cast_one (R:=ℝ), ← Nat.cast_sub hp]
    exact_mod_cast (Nat.div_mul_cancel hm).symm
  have hx : (arg p q i t:ℝ) = 1 + (p-1:ℝ)*((i:ℝ)/q) + (q:ℝ)*t := by
    unfold arg
    rw [he]
    push_cast
    change 1+(m:ℝ)*i*q+q*t = _
    field_simp
  refine ⟨hx,?_⟩
  unfold curve inc
  push_cast
  rw [hx]
  generalize hm' : ((p-1)/q^2:ℕ) = M
  have hp' : (p:ℝ) = (M:ℝ)*q^2+1 := by
    change (p:ℝ)-1 = (((p-1)/q^2:ℕ):ℝ)*q^2 at he
    rw [hm'] at he
    linarith
  rw [hp']
  field_simp
  ring

end Blocks

section Ordering

variable {a b c D K p q i t : ℕ}

private def res (a b c p x : ℕ) := (a*x^2+b*x+c)%p

private lemma point (ha : 0 < a) (hD : D = 2*a+b) (hK : 2 ≤ K)
    (hp : 4*(a+b+c+1) < p) (hq : 0 < q) (hm : q^2 ∣ p-1)
    (hi : (i:ℝ)/q ≤ 1/(4*D:ℝ)) (ht : t < blockSize p D K q) :
    let u := (i:ℝ)/q
    let v := (q:ℝ)*t
    let x := arg p q i t
    u ≤ 1/4 ∧ 1 ≤ (D:ℝ) - 2*a*u ∧ x < p ∧
    (x:ℝ) = 1 + (p-1:ℝ)*u + v ∧ v < (p-1:ℝ)*gap K q ∧
    (res a b c p x:ℝ) = (a+b+c:ℝ)+(p-1:ℝ)*curve a D u + inc a D u v ∧
    0 ≤ inc a D u v ∧ inc a D u v < (p-1:ℝ)*gap K q := by
  let u := (i:ℝ)/q
  let v := (q:ℝ)*t
  have hu0 : 0 ≤ u := by unfold u; positivity
  have hv0 : 0 ≤ v := by unfold v; positivity
  have hva : v ≤ v^2 := by
    unfold v
    exact_mod_cast (show q*t ≤ (q*t)^2 by rw [sq]; exact Nat.le_mul_self _)
  have hD' : 1 ≤ D := by omega
  have hD1 : (1:ℝ) ≤ D := by exact_mod_cast hD'
  have ha' : (1:ℝ) ≤ a := by exact_mod_cast ha
  have hDa : 2*(a:ℝ) ≤ D := by exact_mod_cast (show 2*a ≤ D by omega)
  have hp' : 4*((a:ℝ)+b+c+1) < p := by exact_mod_cast hp
  have hP : (0:ℝ)<p-1 := by linarith [Nat.cast_nonneg (α:=ℝ) b,Nat.cast_nonneg (α:=ℝ) c]
  have hu : u ≤ 1/4 := hi.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have du : (D:ℝ)*u ≤ 1/4 := by
    change u ≤ _ at hi
    rw [le_div_iff₀ (by positivity)] at hi
    linarith
  have slope : (1:ℝ) ≤ D - 2*a*u := by nlinarith
  have hG : 0 ≤ curve a D u := by
    unfold curve
    nlinarith [mul_nonneg hu0 (show 0 ≤ (D:ℝ) - a*u by nlinarith)]
  have hG' : curve a D u ≤ 1/4 := sub_le_self _ (by positivity) |>.trans du
  have hE : 0 ≤ inc a D u v := add_nonneg (mul_nonneg (by linarith) hv0) (by positivity)
  have hv := short_offset hD' hK hq (by omega : 2 ≤ p) ht
  change 2*D*v^2 < _ at hv
  have hE' : inc a D u v < (p-1:ℝ)*gap K q := by
    unfold inc
    refine lt_of_le_of_lt ?_ hv
    nlinarith [mul_nonneg hu0 hv0, mul_nonneg (Nat.cast_nonneg (α:=ℝ) a) (mul_nonneg hu0 hv0),
      mul_le_mul_of_nonneg_right hDa (sq_nonneg v),mul_le_mul_of_nonneg_left hva (Nat.cast_nonneg D)]
  have hv' : v < (p-1:ℝ)*gap K q := lt_of_le_of_lt (by nlinarith [sq_nonneg v]) hv
  have hL := mul_le_mul_of_nonneg_left (gap_le hK hq) hP.le
  obtain ⟨hx,hy⟩ := raw a b c p q i t hq (by omega) hm
  rw [← hD] at hy
  refine ⟨hu,slope,?_,hx,hv',remainder _ _ _ _ hy ?_ ?_,hE,hE'⟩
  · have hx' := mul_le_mul_of_nonneg_left hu hP.le
    change (arg p q i t:ℝ) = 1 + (p-1:ℝ)*u + v at hx
    exact_mod_cast (show (arg p q i t:ℝ) < p by linarith only [hx,hx',hP,hL,hv'])
  · exact add_nonneg (add_nonneg (by positivity) (mul_nonneg hP.le hG)) hE
  · change (a+b+c:ℝ)+(p-1:ℝ)*curve a D u + inc a D u v < p
    linarith only [hp',hL,hE',hP,mul_le_mul_of_nonneg_left hG' hP.le]

end Ordering

section Collect

variable {a b c D K p q r i j t s : ℕ} {S : Finset ℕ}

private abbrev Tag := Σ _ : ℕ, Σ _ : ℕ, ℕ

private def input (p : ℕ) (x : Tag) := arg p x.1 x.2.1 x.2.2

private noncomputable def tags (S : Finset ℕ) (p D K : ℕ) :=
  S.sigma fun q => (chosen S D K q).sigma fun _ => range (blockSize p D K q)

variable (ha : 0 < a) (hD : D = 2*a+b) (hK : 2 ≤ K)
    (hp : 4*(a+b+c+1) < p) (hS : ∀ q ∈ S, q.Prime ∧ 8*D ≤ q)
    (hm : ∀ q ∈ S, q^2 ∣ p-1)
include ha hD hK hp hS hm

private lemma collected {x : Tag} (hx : x ∈ tags S p D K) : input p x < p := by
  rcases x with ⟨q,i,t⟩
  simp only [tags,mem_sigma,mem_range] at hx
  obtain ⟨hq,hi,ht⟩ := hx
  exact (point ha hD hK hp (hS q hq).1.pos (hm _ hq)
    (chosen_bounds (by omega) hi).2.2 ht).2.2.1

private lemma across (hq : q ∈ S) (hr : r ∈ S)
    (hi : i ∈ chosen S D K q) (hj : j ∈ chosen S D K r)
    (ht : t < blockSize p D K q) (hs : s < blockSize p D K r)
    (hne : q ≠ r ∨ i ≠ j) (hu : (i:ℝ)/q ≤ (j:ℝ)/r) :
    arg p q i t < arg p r j s ∧
    res a b c p (arg p q i t) < res a b c p (arg p r j s) := by
  have hd : 0 < D := by omega
  obtain ⟨hi',-, -,hx,hv,hy,-,he⟩ :=
    point ha hD hK hp (hS q hq).1.pos (hm _ hq) (chosen_bounds hd hi).2.2 ht
  obtain ⟨hj',-, -,hx',-,hy',he',-⟩ :=
    point ha hD hK hp (hS r hr).1.pos (hm _ hr) (chosen_bounds hd hj).2.2 hs
  have hgap := separated hd hK hS hq hr hi hj hne
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hu)] at hgap
  have hP : (0:ℝ)<p-1 := sub_pos.mpr (by exact_mod_cast (show 1 < p by omega))
  have hcurve : gap K q < curve a D ((j:ℝ)/r) - curve a D ((i:ℝ)/q) := by
    have hcoef : (1:ℝ) ≤ D - a*((i:ℝ)/q+(j:ℝ)/r) := by
      have h1 : (1:ℝ) ≤ a := by exact_mod_cast ha
      have h2 : 2*(a:ℝ) ≤ D := by exact_mod_cast (show 2*a ≤ D by omega)
      nlinarith only [hi',hj',h1,h2,mul_le_mul_of_nonneg_left (add_le_add hi' hj')
        (Nat.cast_nonneg (α:=ℝ) a)]
    unfold curve
    linarith only [hgap,mul_le_mul_of_nonneg_right hcoef (sub_nonneg.mpr hu)]
  constructor
  · apply Nat.cast_lt (α:=ℝ) |>.mp
    linarith only [hx,hx',hv,mul_lt_mul_of_pos_left hgap hP,
      show (0:ℝ) ≤ (r:ℝ)*s by positivity]
  · apply Nat.cast_lt (α:=ℝ) |>.mp
    linarith only [hy,hy',he,he',mul_lt_mul_of_pos_left hcurve hP]

private lemma within (hq : q ∈ S) (hi : i ∈ chosen S D K q)
    (ht : t < blockSize p D K q) (hs : s < blockSize p D K q) (hts : t < s) :
    arg p q i t < arg p q i s ∧
    res a b c p (arg p q i t) < res a b c p (arg p q i s) := by
  have hi' := (chosen_bounds (by omega : 0 < D) hi).2.2
  have hq' := (hS q hq).1.pos
  obtain ⟨-,hslope,-,-,-,hy,-⟩ := point ha hD hK hp hq' (hm _ hq) hi' ht
  obtain ⟨-,-,-,-,-,hy',-⟩ := point ha hD hK hp hq' (hm _ hq) hi' hs
  refine ⟨Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hts hq') _,?_⟩
  apply Nat.cast_lt (α:=ℝ) |>.mp
  rw [hy,hy',add_lt_add_iff_left,inc,inc]
  have hv : (q:ℝ)*t < (q:ℝ)*s := by exact_mod_cast Nat.mul_lt_mul_of_pos_left hts hq'
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hv (by linarith only [hslope]))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hv.le _) (by positivity))

private lemma order_tags {x y : Tag} (hx : x ∈ tags S p D K) (hy : y ∈ tags S p D K)
    (hne : x ≠ y) :
    (input p x < input p y ∧ res a b c p (input p x) < res a b c p (input p y)) ∨
    (input p y < input p x ∧ res a b c p (input p y) < res a b c p (input p x)) := by
  rcases x with ⟨q,i,t⟩
  rcases y with ⟨r,j,s⟩
  simp only [tags,mem_sigma,mem_range] at hx hy
  obtain ⟨hq,hi,ht⟩ := hx
  obtain ⟨hr,hj,hs⟩ := hy
  by_cases h : q ≠ r ∨ i ≠ j
  · rcases le_total ((i:ℝ)/q) ((j:ℝ)/r) with h' | h'
    · exact Or.inl (across ha hD hK hp hS hm hq hr hi hj ht hs h h')
    · exact Or.inr (across ha hD hK hp hS hm hr hq hj hi hs ht (h.imp Ne.symm Ne.symm) h')
  push Not at h
  rcases h with ⟨rfl,rfl⟩
  have h : t ≠ s := fun h => hne (by rw [h])
  rcases lt_or_gt_of_ne h with hts | hts
  · exact Or.inl (within ha hD hK hp hS hm hq hi ht hs hts)
  · exact Or.inr (within ha hD hK hp hS hm hq hi hs ht hts)

end Collect

private theorem large_chains {a b c D K p : ℕ} {S : Finset ℕ}
    (ha : 0 < a) (hD : D = 2*a+b) (hK : 2 ≤ K) (hp : 4*(a+b+c+1) < p)
    (hS : ∀ q ∈ S, q.Prime ∧ 8*D ≤ q) (hm : ∀ q ∈ S, q^2 ∣ p-1)
    (hH : (∑ r ∈ S, (1:ℝ)/r) ≤ (K:ℝ)^2/(32*D)) :
    ∃ T : Finset ℕ, T ⊆ range p ∧ StrictMonoOn (fun x : ℕ => (a*x^2+b*x+c)%p) ↑T ∧
      Real.sqrt p/(64*D^2*K) * (∑ q ∈ S, (1:ℝ)/q) ≤ T.card := by
  let T := tags S p D K
  refine ⟨T.image (input p),?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (collected ha hD hK hp hS hm hi)
  · intro x hx y hy hxy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    have hne : i ≠ j := fun h => hxy.ne (congrArg (input p) h)
    exact ((order_tags ha hD hK hp hS hm hi hj hne).resolve_right
      (fun h => (not_lt.mpr hxy.le) h.1)).2
  · have hinj : Set.InjOn (input p) ↑T := by
      intro i hi j hj he
      by_contra hne
      exact (order_tags ha hD hK hp hS hm hi hj hne).elim
        (fun h => h.1.ne he) (fun h => h.1.ne he.symm)
    rw [card_image_of_injOn hinj,mul_sum]
    simp only [T,tags,card_sigma,card_range,sum_const,smul_eq_mul,Nat.cast_sum,Nat.cast_mul]
    refine sum_le_sum fun q hq => ?_
    have hq' := (hS q hq).1.pos
    have hd : 0 < D := by omega
    have hk : 0 < K := by omega
    have hc := many hd hk hS hq hH
    have hb : Real.sqrt p/(4*D*K*q^2) ≤ blockSize p D K q := Nat.le_ceil _
    exact le_trans (le_of_eq (by field_simp; ring))
      (mul_le_mul hc hb (by positivity) (by positivity))


/-- The normalized lengths of strictly increasing chains for each such quadratic
are unbounded on every tail of the primes. -/
theorem quadratic_chains (a b c : ℕ) (ha : 0 < a) (L : ℝ) (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ ∃ T : Finset ℕ, T ⊆ range p ∧
      StrictMonoOn (fun x : ℕ => (a*x^2+b*x+c)%p) ↑T ∧ L * Real.sqrt p < T.card := by
  let D := 2*a+b
  have hD : 2 ≤ D := by unfold D; omega
  have hd : 0 < (D:ℝ) := by exact_mod_cast (by omega : 0 < D)
  obtain ⟨K,hk⟩ := exists_nat_gt (max (64*(D:ℝ)) (L*(4096*D^3)))
  have ⟨hk1,hk2⟩ := max_lt_iff.mp hk
  have hK : 2 ≤ K := by
    exact_mod_cast (show (2:ℝ) ≤ K by linarith [show (2:ℝ) ≤ D by exact_mod_cast hD])
  have hkp : 0 < (K:ℝ) := by linarith
  let R : ℝ := (K:ℝ)^2/(64*D)
  have hR : 1 ≤ R := by
    apply (le_div_iff₀ (by positivity : 0 < (64:ℝ)*D)).mpr
    nlinarith [show (2:ℝ) ≤ K by exact_mod_cast hK]
  obtain ⟨S,hS,hlo,hhi⟩ := primes_slice R (by linarith) (8*D)
  obtain ⟨p,hp,hpN,hm⟩ := big_modulus S (fun q h => ⟨(hS q h).1,by have := (hS q h).2; omega⟩)
    (max N (4*(a+b+c+1)))
  have hh : (∑ r ∈ S, (1:ℝ)/r) ≤ (K:ℝ)^2/(32*D) := by
    rw [show (K:ℝ)^2/(32*D) = R+R by unfold R; ring]
    linarith
  obtain ⟨T,ht,hs,hc⟩ := large_chains ha rfl hK (max_lt_iff.mp hpN).2 hS hm hh
  refine ⟨p,hp,(max_lt_iff.mp hpN).1,T,ht,hs,?_⟩
  have hpos : 0 < Real.sqrt p := Real.sqrt_pos.mpr (by exact_mod_cast hp.pos)
  calc
    _ < (K/(4096*(D:ℝ)^3)) * Real.sqrt p :=
      mul_lt_mul_of_pos_right ((lt_div_iff₀ (by positivity)).mpr hk2) hpos
    _ = Real.sqrt p/(64*(D:ℝ)^2*K)*R := by unfold R; field_simp; ring
    _ ≤ _ := le_trans (mul_le_mul_of_nonneg_left hlo (by positivity)) hc

end OMA.S_mo_290565

open OMA.S_mo_290565 Finset in
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c4e8f756cdd05271df911be0159104beca09625b/proofs/mo-290565.lean#L1012-L1053 (via LTS Wiki)
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_290565.main) := by
  intro h
  obtain ⟨N,hN⟩ := h 1 one_pos
  obtain ⟨p,hp,hn,T,ht,hs,hc⟩ := quadratic_chains 1 0 0 one_pos 3 N
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/c4e8f756cdd05271df911be0159104beca09625b/proofs/mo-290565.lean#L975-L992 (via LTS Wiki)
  have hle : T.card ≤ squareLIS p := by
    classical
    unfold squareLIS
    apply Finset.le_sup (f := Finset.card)
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨ht,fun x hx y hy hxy => ?_⟩
    simpa using (hs hx hy hxy).le
  have hbound := (abs_lt.mp (hN p hp hn.le)).2
  have hlt : (squareLIS p : ℝ)/Real.sqrt p < 3 := by linarith
  rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by exact_mod_cast hp.pos))] at hlt
  exact (not_lt.mpr (show (T.card:ℝ) ≤ squareLIS p by exact_mod_cast hle)) (hlt.trans hc)

namespace OMA.S_mo_290565
open Finset

/-- A fixed translation makes all three coefficients nonnegative. Only a
bounded number of indices could cross the end of the residue interval. -/
private theorem shifted_chains (a b c : ℤ) (ha : 0 < a) (L : ℝ) (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ ∃ T : Finset ℤ, T ⊆ Ico 0 (p:ℤ) ∧
      StrictMonoOn (fun x : ℤ => (a*x^2+b*x+c)%p) ↑T ∧ L * Real.sqrt p < T.card := by
  let M := b.natAbs + c.natAbs + 1
  let m := (M:ℤ)
  have hm : 0 < m := by unfold m M; omega
  have ham : m ≤ a*m := by nlinarith
  let B := 2*a*m+b
  let C := (a*m+b)*m+c
  have hB : 0 ≤ B := by unfold B; rw [mul_assoc]; unfold m M at *; omega
  have hC : 0 ≤ C := by
    have h1 : 1 ≤ a*m+b := by unfold m M at *; omega
    have h2 : 0 ≤ m+c := by unfold m M; omega
    unfold C; nlinarith
  obtain ⟨p,hp,hN,S,hS,hs,hc⟩ := quadratic_chains a.toNat B.toNat C.toNat
    (by omega) (L+M) (max N M)
  let U := S \ Ico (p-M) p
  let f := fun x : ℕ => (x:ℤ)+m
  have hu : U ⊆ S := sdiff_subset
  refine ⟨p,hp,(max_lt_iff.mp hN).1,U.image f,?_,?_,?_⟩
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    have hxp := mem_range.mp (hS (hu hx))
    have he := (mem_sdiff.mp hx).2
    rw [mem_Ico] at he
    unfold f m
    rw [mem_Ico]
    omega
  · have eq (i : ℕ) : (a*f i^2+b*f i+c)%p =
        (((a.toNat*i^2+B.toNat*i+C.toNat)%p:ℕ):ℤ) := by
      rw [Int.natCast_emod]
      push_cast
      rw [Int.toNat_of_nonneg ha.le, Int.toNat_of_nonneg hB, Int.toNat_of_nonneg hC]
      congr 1
      dsimp [f,B,C]; ring
    intro x hx y hy hxy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    dsimp only
    rw [eq,eq]
    dsimp [f] at hxy
    exact_mod_cast hs (hu hi) (hu hj) (show i < j by omega)
  · rw [card_image_of_injective _ (show Function.Injective f by intro i j h; unfold f at h; omega)]
    have hbnd : S.card ≤ U.card + M := by
      have h1 := card_le_card (subset_union_left (s₁ := S) (s₂ := Ico (p-M) p))
      rw [← card_sdiff_add_card, Nat.card_Ico] at h1
      unfold U; omega
    have hsq : 1 ≤ Real.sqrt p := Real.one_le_sqrt.mpr (by exact_mod_cast hp.one_le)
    have hm' : (S.card:ℝ) ≤ U.card + (M:ℝ) := by exact_mod_cast hbnd
    nlinarith [mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg (α := ℝ) M)]

/-- Every genuine integral quadratic has unbounded normalized strict chain
length along primes. Reflect both coordinates for negative leading term. -/
theorem signed_quadratic_chains (a b c : ℤ) (ha : a ≠ 0) (L : ℝ) (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ ∃ T : Finset ℤ, T ⊆ Ico 0 (p:ℤ) ∧
      StrictMonoOn (fun x : ℤ => (a*x^2+b*x+c)%p) ↑T ∧ L * Real.sqrt p < T.card := by
  rcases ha.lt_or_gt with h | h
  · let Q := fun x : ℤ => -a*x^2+(b-2*a)*x+(b-a-c-1)
    obtain ⟨p,hp,hN,S,hS,hs,hc⟩ :=
      shifted_chains (-a) (b-2*a) (b-a-c-1) (by omega) L N
    let f := fun x : ℤ => (p:ℤ)-1-x
    have hf : Function.Injective f := by intro x y he; unfold f at he; omega
    have eq (x : ℤ) : (a*f x^2+b*f x+c)%p = f (Q x%p) := by
      have hpos : 0 < (p:ℤ) := by exact_mod_cast hp.pos
      have he : a*f x^2+b*f x+c ≡ -1-Q x [ZMOD p] := by
        apply Int.modEq_iff_dvd.mpr
        refine ⟨-(a*(p-2-2*x)+b),?_⟩
        dsimp [f,Q]; ring
      have he' : -1-Q x ≡ f (Q x%p) [ZMOD p] := by
        apply Int.modEq_iff_dvd.mpr
        refine ⟨1+Q x / p,?_⟩
        unfold f; linear_combination -(Int.emod_add_mul_ediv (Q x) (p:ℤ))
      have h0 := Int.emod_nonneg (Q x) hpos.ne'
      have h1 := Int.emod_lt_of_pos (Q x) hpos
      exact (he.trans he').eq.trans (Int.emod_eq_of_lt (by unfold f; omega) (by unfold f; omega))
    refine ⟨p,hp,hN,S.image f,?_,?_,by rwa [card_image_of_injective _ hf]⟩
    · intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      have := mem_Ico.mp (hS hx)
      rw [mem_Ico]; unfold f; omega
    · intro x hx y hy hxy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
      dsimp only
      rw [eq,eq]
      unfold f at *
      have hh : Q j % p < Q i % p := hs hj hi (by omega)
      omega
  · exact shifted_chains a b c h L N

end OMA.S_mo_290565
