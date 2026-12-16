import OMAReductions.R_oeis_a260554_R1
import Mathlib

/-!
Prime-power errors in the Green–Sawhney weighted count, for the
reduction by @survexman. A proper prime power up to M is encoded by
an integer up to √M and one bit. For the quadratic output we also
need to bound the number of representations. Away from the diagonal
and the first coordinate 2, the output prime power determines both
prime inputs. The proof uses only a difference of squares and the
coprimality of one factor with the prime power.
-/

open Finset ArithmeticFunction Filter

namespace PrimePowerErrors

private def powers (M : ℕ) : Finset ℕ :=
  let T := range (M.sqrt+1)
  (T.image (fun a => a^2)) ∪ (T.image (fun a => a^2*a.minFac))

private lemma powers_card (M : ℕ) : (powers M).card ≤ 2*(M.sqrt+1) := by
  unfold powers
  dsimp only
  exact (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans
    (by rw [card_range]; omega))

private lemma powers_mem {m M : ℕ} (hm : m ≤ M) (h : IsPrimePow m) (hn : ¬ m.Prime) :
    m ∈ powers M := by
  obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff _).mp h
  have hk2 : 2 ≤ k := by
    by_contra! h
    exact hn (by rw [show k = 1 by omega, pow_one]; exact hp)
  let a := p^(k/2)
  have ha : a ∈ range (M.sqrt+1) := by
    apply mem_range.mpr
    apply Nat.lt_succ_iff.mpr
    apply Nat.le_sqrt'.mpr
    dsimp [a]
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right hp.pos (show k/2*2 ≤ k by omega)).trans hm
  apply mem_union.mpr
  rcases Nat.mod_two_eq_zero_or_one k with he|he
  · left
    exact mem_image.mpr ⟨a,ha,by dsimp [a]; rw [← pow_mul,show k/2*2=k by omega]⟩
  · right
    refine mem_image.mpr ⟨a,ha,?_⟩
    dsimp [a]
    rw [hp.pow_minFac (by omega : k/2 ≠ 0), ← pow_mul, ← pow_succ,
      show k/2*2+1=k by omega]

private def Q (x y : ℕ) := x^2 + 4*y^2

private lemma avoided {p x y : ℕ} (hp : p.Prime) (hx : x.Prime) (hy : y.Prime)
    (h2 : x ≠ 2) (hd : x ≠ y) (h : p ∣ Q x y) :
    ¬p ∣ 2 ∧ ¬p ∣ x ∧ ¬p ∣ y := by
  unfold Q at h
  have hpx (he : p ∣ 4*y^2) : p = x :=
    (Nat.dvd_prime hx).mp (hp.dvd_of_dvd_pow ((Nat.dvd_add_iff_left he).mpr h))
      |>.resolve_left hp.ne_one
  have hn : ¬p ∣ 2 := by
    intro ht
    have hh := ((Nat.dvd_prime Nat.prime_two).mp ht).resolve_left hp.ne_one
    exact h2 ((hpx (by rw [hh]; omega)).symm.trans hh)
  have hf : ¬p ∣ 4 := fun h4 => hn (hp.dvd_of_dvd_pow (n := 2) (by simpa using h4))
  have hu : ¬p ∣ x := by
    intro ht
    have h' := (Nat.dvd_add_iff_right (dvd_pow ht (by decide : 2 ≠ 0))).mpr h
    have hv := hp.dvd_of_dvd_pow ((hp.dvd_mul.mp h').resolve_left hf)
    exact hd ((((Nat.dvd_prime hx).mp ht).resolve_left hp.ne_one).symm.trans
      (((Nat.dvd_prime hy).mp hv).resolve_left hp.ne_one))
  exact ⟨hn, hu,fun ht => hu (dvd_of_eq (hpx (dvd_mul_of_dvd_right
    (dvd_pow ht (by decide : 2 ≠ 0)) _)))⟩

private lemma cross {q x y u v : ℕ} (hx : x.Prime) (hy : y.Prime) (hu : u.Prime)
    (hv : v.Prime) (hx2 : x ≠ 2) (hu2 : u ≠ 2) (hxy : x ≠ y) (huv : u ≠ v)
    (h1 : Q x y = q) (h2 : Q u v = q) (hq : IsPrimePow q) (hle : u*y ≤ x*v) :
    x*v = u*y := by
  obtain ⟨p,k,hp,hk,hpk⟩ := (isPrimePow_nat_iff _).mp hq
  have hpd : p ∣ q := hpk ▸ dvd_pow_self p hk.ne'
  obtain ⟨ht,hpx,_⟩ := avoided hp hx hy hx2 hxy (h1.symm ▸ hpd)
  have hpv := (avoided hp hu hv hu2 huv (h2.symm ▸ hpd)).2.2
  have hprod : q ∣ (x*v+u*y)*(x*v-u*y) := by
    have hqv : q*v^2 = (x*v)^2+4*y^2*v^2 := by rw [← h1]; unfold Q; ring
    have hqy : q*y^2 = (u*y)^2+4*y^2*v^2 := by rw [← h2]; unfold Q; ring
    have he : (x*v+u*y)*(x*v-u*y) = q*v^2 - q*y^2 := by
      apply Nat.eq_sub_of_add_eq
      rw [hqy,hqv]
      have h := Nat.sub_add_cancel hle
      nlinarith only [congrArg (· * (x*v+u*y)) h]
    rw [he]
    exact Nat.dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)
  have hxp := hx.pos
  have hyp := hy.pos
  have hvp := hv.pos
  have hub : 2*(x*v) < q := by
    unfold Q at h1 h2
    have hm := Nat.mul_lt_mul_of_lt_of_lt (show x^2 < q by nlinarith)
      (show 4*v^2 < q by nlinarith [hu.pos])
    by_contra! hh
    nlinarith only [hm, Nat.mul_le_mul hh hh]
  have hs : ¬q ∣ x*v+u*y := by
    intro he
    have := Nat.le_of_dvd (by positivity) he
    omega
  have hc : ¬p ∣ x*v+u*y := by
    intro he
    have hd : ¬p ∣ x*v-u*y := by
      intro hd
      have hh := dvd_add he hd
      rw [show x*v+u*y+(x*v-u*y) = 2*(x*v) by omega] at hh
      exact hp.dvd_mul.mp ((hp.dvd_mul.mp hh).resolve_left ht) |>.elim hpx hpv
    have hc : Nat.Coprime q (x*v-u*y) := hpk ▸ (hp.coprime_pow_of_not_dvd hd).symm
    exact hs (hc.dvd_of_dvd_mul_right hprod)
  have hcop : Nat.Coprime q (x*v+u*y) := hpk ▸ (hp.coprime_pow_of_not_dvd hc).symm
  have hd := hcop.dvd_of_dvd_mul_left hprod
  by_contra he
  have := Nat.le_of_dvd (by omega : 0 < x*v-u*y) hd
  omega

private def clean (a : ℕ × ℕ) : Prop :=
  a.1.Prime ∧ a.2.Prime ∧ a.1 ≠ 2 ∧ a.1 ≠ a.2 ∧
  IsPrimePow (Q a.1 a.2) ∧ ¬ (Q a.1 a.2).Prime

private lemma unique {a b : ℕ × ℕ} (ha : clean a) (hb : clean b)
    (he : Q a.1 a.2 = Q b.1 b.2) : a = b := by
  obtain ⟨x,y⟩ := a
  obtain ⟨u,v⟩ := b
  change Q x y = Q u v at he
  obtain ⟨hx,hy,hx2,hxy,hq,_⟩ := ha
  obtain ⟨hu,hv,hu2,huv,_,_⟩ := hb
  have hc : x*v = u*y := by
    rcases le_total (u*y) (x*v) with h|h
    · exact cross hx hy hu hv hx2 hu2 hxy huv rfl he.symm hq h
    · exact (cross hu hv hx hy hu2 hx2 huv hxy he.symm rfl hq h).symm
  have hd : x ∣ u*y := hc ▸ dvd_mul_right x v
  have hx' : x = u := by
    have hh := (Nat.coprime_primes hx hy).mpr hxy
    exact ((Nat.dvd_prime hu).mp (hh.dvd_of_dvd_mul_right hd)).resolve_left hx.ne_one
  subst u
  rw [Nat.eq_of_mul_eq_mul_left hx.pos hc]

private lemma qBound {N : ℕ} {a : ℕ × ℕ}
    (ha : a ∈ range (N+1) ×ˢ range (N+1)) : Q a.1 a.2 ≤ 5*N^2 := by
  obtain ⟨hx,hy⟩ := mem_product.mp ha
  have hu := Nat.lt_succ_iff.mp (mem_range.mp hx)
  have hv := Nat.lt_succ_iff.mp (mem_range.mp hy)
  unfold Q
  nlinarith [Nat.mul_le_mul hu hu, Nat.mul_le_mul hv hv]

private def exceptional (a : ℕ × ℕ) : Prop :=
  ¬ (a.1.Prime ∧ a.2.Prime ∧ (Q a.1 a.2).Prime) ∧
    IsPrimePow a.1 ∧ IsPrimePow a.2 ∧ IsPrimePow (Q a.1 a.2)

private lemma count (N : ℕ) (hN : 1 ≤ N) (S : Finset (ℕ × ℕ))
    (hS : ∀ a ∈ S, a ∈ range (N+1) ×ˢ range (N+1) ∧ exceptional a) :
    S.card ≤ 28*N.sqrt*N := by
  classical
  let R := range (N+1)
  let A := (insert 2 (powers N)) ×ˢ R
  let B := R ×ˢ powers N
  let C := R.image fun x => (x,x)
  let T := S.filter clean
  have hT : T.card ≤ (powers (5*N^2)).card := by
    apply card_le_card_of_injOn (fun a => Q a.1 a.2)
    · intro a ha
      obtain ⟨h,_,_,_,_,hp,hn⟩ := mem_filter.mp ha
      exact powers_mem (qBound (hS _ h).1) hp hn
    · intro a ha b hb he
      exact unique (mem_filter.mp ha).2 (mem_filter.mp hb).2 he
  have hsub : S ⊆ A ∪ (B ∪ (C ∪ T)) := by
    intro a ha
    obtain ⟨h,hnot,hx,hy,hq⟩ := hS a ha
    obtain ⟨hr,hs⟩ := mem_product.mp h
    simp only [mem_union]
    by_cases h2 : a.1 = 2
    · exact Or.inl (mem_product.mpr ⟨mem_insert.mpr (.inl h2), hs⟩)
    by_cases hp : a.1.Prime
    · right
      by_cases hp' : a.2.Prime
      · right
        by_cases he : a.1 = a.2
        · exact Or.inl (mem_image.mpr ⟨a.1,hr,Prod.ext rfl he⟩)
        · exact Or.inr (mem_filter.mpr ⟨ha,hp,hp',h2,he,hq,fun ht => hnot ⟨hp,hp',ht⟩⟩)
      · exact Or.inl (mem_product.mpr ⟨hr,powers_mem
          (Nat.lt_succ_iff.mp (mem_range.mp hs)) hy hp'⟩)
    · exact Or.inl (mem_product.mpr ⟨mem_insert.mpr (.inr (powers_mem
        (Nat.lt_succ_iff.mp (mem_range.mp hr)) hx hp)),hs⟩)
  have hA : A.card ≤ (2*(N.sqrt+1)+1)*(N+1) := by
    dsimp only [A,R]
    rw [card_product,card_range]
    exact Nat.mul_le_mul_right _ ((card_insert_le _ _).trans (Nat.add_le_add_right (powers_card _) _))
  have hB : B.card ≤ (N+1)*(2*(N.sqrt+1)) := by
    dsimp only [B,R]
    rw [card_product,card_range]
    exact Nat.mul_le_mul_left _ (powers_card N)
  have hC : C.card ≤ N+1 := card_image_le.trans (card_range _).le
  have hL : (5*N^2).sqrt ≤ 3*N := by
    apply Nat.le_of_lt_succ
    rw [Nat.sqrt_lt']
    nlinarith
  have hD : T.card ≤ 2*(3*N+1) := (hT.trans (powers_card _)).trans (by omega)
  have htot : S.card ≤ A.card + (B.card + (C.card + T.card)) :=
    (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)) _))
  have hsq : 1 ≤ N.sqrt := Nat.le_sqrt.mpr (by omega)
  nlinarith only [htot,hA,hB,hC,hD,hN,hsq,Nat.mul_le_mul_left N hsq,
    Nat.mul_le_mul_left N.sqrt hN]

private noncomputable def weight (a : ℕ × ℕ) :=
  if a.1.Prime ∧ a.2.Prime ∧ (Q a.1 a.2).Prime then (0 : ℝ)
  else vonMangoldt a.1 * vonMangoldt a.2 * vonMangoldt (Q a.1 a.2)

private lemma zero_outside (a : ℕ × ℕ) (h : ¬exceptional a) : weight a = 0 := by
  unfold weight
  split_ifs with h'
  · rfl
  by_contra hn
  have ha := left_ne_zero_of_mul (left_ne_zero_of_mul hn)
  have hb := right_ne_zero_of_mul (left_ne_zero_of_mul hn)
  have hc := right_ne_zero_of_mul hn
  exact h ⟨h',vonMangoldt_ne_zero_iff.mp ha,vonMangoldt_ne_zero_iff.mp hb,
    vonMangoldt_ne_zero_iff.mp hc⟩

private lemma weight_bound (N : ℕ) (hN : 5 ≤ N) (a : ℕ × ℕ)
    (ha : a ∈ range (N+1) ×ˢ range (N+1)) :
    weight a ≤ (3 * Real.log (N : ℝ))^3 := by
  have h0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hΛ (m : ℕ) (hm : m ≤ 5*N^2) : vonMangoldt m ≤ 3 * Real.log (N : ℝ) := by
    refine vonMangoldt_le_log.trans ?_
    rcases Nat.eq_zero_or_pos m with rfl|hp
    · simp [h0]
    have h' : (m : ℝ) ≤ (N : ℝ)^3 := by
      exact_mod_cast (show m ≤ N^3 by nlinarith [Nat.mul_le_mul_right (N^2) hN])
    simpa [Real.log_pow] using Real.log_le_log (by positivity) h'
  have hq := qBound ha
  obtain ⟨hx,hy⟩ := mem_product.mp ha
  have hu := Nat.lt_succ_iff.mp (mem_range.mp hx)
  have hv := Nat.lt_succ_iff.mp (mem_range.mp hy)
  unfold weight
  split_ifs
  · positivity
  rw [pow_succ, sq]
  exact mul_le_mul (mul_le_mul (hΛ _ (by nlinarith)) (hΛ _ (by nlinarith))
    vonMangoldt_nonneg (by positivity)) (hΛ _ hq) vonMangoldt_nonneg (by positivity)

private lemma estimate (N : ℕ) (hN : 5 ≤ N) :
    (∑ a ∈ range (N+1) ×ˢ range (N+1), weight a) ≤
      756 * Real.sqrt (N : ℝ) * N * Real.log (N : ℝ)^3 := by
  classical
  let R := range (N+1) ×ˢ range (N+1)
  let S := R.filter exceptional
  have hs : S.card ≤ 28*N.sqrt*N := count N (by omega) S (fun _ h => mem_filter.mp h)
  have hc : (S.card : ℝ) ≤ 28 * Real.sqrt (N : ℝ) * N := by
    have hh : (N.sqrt : ℝ) ≤ Real.sqrt N := by
      apply (Real.le_sqrt (by positivity) (by positivity)).mpr
      exact_mod_cast Nat.sqrt_le' N
    have h' : (S.card : ℝ) ≤ 28 * (N.sqrt : ℝ) * N := by exact_mod_cast hs
    exact h'.trans (by gcongr)
  have h0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  calc
    (∑ a ∈ R, weight a) = ∑ a ∈ S, weight a := by
      symm
      exact sum_subset (filter_subset _ _) fun a ha hn =>
        zero_outside a (fun h => hn (mem_filter.mpr ⟨ha,h⟩))
    _ ≤ ∑ _a ∈ S, (3 * Real.log (N : ℝ))^3 :=
      sum_le_sum (fun a ha => weight_bound N hN a (mem_filter.mp ha).1)
    _ = (S.card : ℝ) * (3 * Real.log (N : ℝ))^3 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (28 * Real.sqrt (N : ℝ) * N) * (3 * Real.log (N : ℝ))^3 :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by ring

end PrimePowerErrors

open PrimePowerErrors

theorem OMA.solution : OMA.R_oeis_a260554_R1.H2 := by
  intro ε hε
  have hl : ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ)^3 ≤ (ε/756)*Real.sqrt n := by
    have h := (isLittleO_log_rpow_rpow_atTop (3 : ℕ) (by norm_num : (0 : ℝ) < 1/2)).bound
      (show 0 < ε/756 by positivity)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with n hn
    simp only [Real.rpow_natCast, Real.norm_eq_abs, ← Real.sqrt_eq_rpow,
      abs_of_nonneg (Real.sqrt_nonneg _)] at hn
    exact (le_abs_self _).trans hn
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hl.and (eventually_ge_atTop 5))
  refine ⟨M, fun N hN => ?_⟩
  obtain ⟨h,hh⟩ := hM N hN
  have he := estimate N hh
  rw [sum_product] at he
  refine he.trans ?_
  calc
    _ ≤ 756 * Real.sqrt (N : ℝ) * N * ((ε/756)*Real.sqrt N) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = ε * (Real.sqrt N)^2 * N := by ring
    _ = _ := by rw [Real.sq_sqrt (by positivity)]; ring
