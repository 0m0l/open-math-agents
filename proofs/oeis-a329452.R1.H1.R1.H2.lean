import OMAReductions.R_oeis_a329452_R1_H1_R1
import Mathlib

/-!
A second-moment upper-bound sieve for three fixed shifts.
All local factors equal -1 on the three excluded residues and 3/(p-3)
elsewhere. Distinct products of these mean-zero factors are orthogonal
over a common period. To bound their total weight from below, group the
reciprocal weights of triples of integers by their joint prime support.
Removing one occurrence of p in any of the three coordinates bounds each
group by the product of the local weights.
-/

namespace TripleShift
open Finset
noncomputable section

private def wt (p : ℕ) : ℝ := 3 / ((p:ℝ) - 3)
private def bad (x y z p : ℕ) : Finset ℕ := {p-1-x, p-1-y, p-1-z}

private def loc (x y z p k : ℕ) : ℝ :=
  if k % p ∈ bad x y z p then -1 else wt p

private def Good (x y z p : ℕ) : Prop :=
  p.Prime ∧ 6 < p ∧ x < p ∧ y < p ∧ z < p

private def V (x y z : ℕ) (S : Finset ℕ) (k : ℕ) : ℝ := ∏ p ∈ S, loc x y z p k
private def W (S : Finset ℕ) : ℝ := ∏ p ∈ S, wt p

private lemma wt_nonnegative {p : ℕ} (h : 6 < p) : 0 ≤ wt p := by
  have hp : (6:ℝ) < p := by exact_mod_cast h
  exact div_nonneg (by norm_num) (by linarith)

private lemma loc_bound {x y z p : ℕ} (hp : Good x y z p) (k : ℕ) :
    |loc x y z p k| ≤ 1 := by
  have h : (6:ℝ) < p := by exact_mod_cast hp.2.1
  unfold loc
  split
  · norm_num
  · rw [abs_of_nonneg (wt_nonnegative hp.2.1)]
    exact (div_le_iff₀ (by linarith : 0 < (p:ℝ)-3)).mpr (by linarith)

private lemma loc_sum {x y z p : ℕ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hp : Good x y z p) (a b : ℝ) :
    (∑ k ∈ range p, if k % p ∈ bad x y z p then a else b) =
      3*a + ((p:ℝ)-3)*b := by
  rcases hp with ⟨_, h, hx, hy, hz⟩
  have hs : bad x y z p ⊆ range p := by
    intro i hi
    simp [bad] at hi
    rw [mem_range]
    omega
  have hc : (bad x y z p).card = 3 := by
    unfold bad
    rw [card_insert_of_notMem (by simp; omega), card_insert_of_notMem (by simp; omega),
      card_singleton]
  calc
    _ = ∑ k ∈ range p, ((if k ∈ bad x y z p then a-b else 0) + b) := by
      apply sum_congr rfl
      intro i hi
      rw [Nat.mod_eq_of_lt (mem_range.mp hi)]
      split <;> ring
    _ = _ := by
      rw [sum_add_distrib, ← sum_filter,
        show (range p).filter (· ∈ bad x y z p) = bad x y z p from
          Finset.ext (fun i => by simp only [mem_filter]; exact and_iff_right_of_imp (@hs i)),
        sum_const, sum_const, hc, card_range]
      simp only [nsmul_eq_mul, Nat.cast_ofNat]
      ring

private lemma moments {x y z p : ℕ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hp : Good x y z p) :
    (∑ k ∈ range p, loc x y z p k) = 0 ∧
    (∑ k ∈ range p, loc x y z p k * loc x y z p k) = (p:ℝ) * wt p := by
  have h : (6:ℝ) < p := by exact_mod_cast hp.2.1
  have hn : (p:ℝ)-3 ≠ 0 := by linarith
  constructor
  · rw [show (∑ k ∈ range p, loc x y z p k) = _ from loc_sum hxy hxz hyz hp (-1) (wt p)]
    unfold wt
    field_simp
    ring
  · calc
      _ = ∑ k ∈ range p, if k % p ∈ bad x y z p then 1 else wt p * wt p := by
        apply sum_congr rfl
        intro i _
        unfold loc
        split <;> ring
      _ = _ := by
        rw [loc_sum hxy hxz hyz hp]
        unfold wt
        field_simp
        ring



private def period (S : Finset ℕ) := ∏ p ∈ S, p

private lemma period_pos {x y z : ℕ} {S : Finset ℕ} (hs : ∀ p ∈ S, Good x y z p) :
    0 < period S := Finset.prod_pos fun p h => (hs p h).1.pos

private lemma periodic_prod (S : Finset ℕ) (f : ℕ → ℕ → ℝ)
    (hf : ∀ p k, f p (k % p) = f p k) (k : ℕ) :
    (∏ p ∈ S, f p (k % period S)) = ∏ p ∈ S, f p k := by
  refine prod_congr rfl fun p hp => ?_
  calc
    _ = f p (k % period S % p) := (hf _ _).symm
    _ = _ := by rw [Nat.mod_mod_of_dvd k (show p ∣ period S from
      dvd_prod_of_mem (fun t => t) hp), hf]

private lemma sum_crt {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (f g : ℕ → ℝ) (hf : ∀ k, f (k % a) = f k) (hg : ∀ k, g (k % b) = g k) :
    (∑ k ∈ range (a*b), f k * g k) = (∑ i ∈ range a, f i) * (∑ j ∈ range b, g j) := by
  rw [sum_mul_sum, ← sum_product (range a) (range b) (fun ij => f ij.1 * g ij.2)]
  change _ = ∑ ij ∈ range a ×ˢ range b, f ij.1 * g ij.2
  refine sum_bij (fun k _ => (k % a, k % b)) (fun k _ =>
    mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ ha), mem_range.mpr (Nat.mod_lt _ hb)⟩)
    ?_ ?_ ?_
  · intro i hi j hj he
    have h : i % (a*b) = j % (a*b) :=
      (Nat.modEq_and_modEq_iff_modEq_mul hab).mp
        ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
    rwa [Nat.mod_eq_of_lt (mem_range.mp hi), Nat.mod_eq_of_lt (mem_range.mp hj)] at h
  · rintro ⟨i,j⟩ hij
    obtain ⟨hi,hj⟩ := mem_product.mp hij
    refine ⟨(Nat.chineseRemainder hab i j).val, mem_range.mpr
      (Nat.chineseRemainder_lt_mul hab _ _ ha.ne' hb.ne'), ?_⟩
    have he : (Nat.chineseRemainder hab i j).val % a = i % a :=
      (Nat.chineseRemainder hab i j).property.1
    have he' : (Nat.chineseRemainder hab i j).val % b = j % b :=
      (Nat.chineseRemainder hab i j).property.2
    exact Prod.ext (he.trans (Nat.mod_eq_of_lt (mem_range.mp hi)))
      (he'.trans (Nat.mod_eq_of_lt (mem_range.mp hj)))
  · intro k _
    simp only [hf, hg]

private lemma factor_sum {x y z : ℕ} (S : Finset ℕ) (hs : ∀ p ∈ S, Good x y z p)
    (f : ℕ → ℕ → ℝ) (hf : ∀ p k, f p (k % p) = f p k) :
    (∑ k ∈ range (period S), ∏ p ∈ S, f p k) =
    ∏ p ∈ S, ∑ k ∈ range p, f p k := by
  induction S using Finset.induction_on with
  | empty => simp [period]
  | @insert a s ha ih =>
    have hs' : ∀ p ∈ s, Good x y z p := fun p h => hs p (mem_insert_of_mem h)
    have pa := (hs a (mem_insert_self ..)).1
    have cp : a.Coprime (period s) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      exact (Nat.coprime_primes pa (hs' p hp).1).mpr fun he => ha (he ▸ hp)
    rw [show period (insert a s) = a * period s from prod_insert ha,
      prod_insert ha, ← ih hs']
    simp_rw [prod_insert ha]
    exact sum_crt pa.pos (period_pos hs') cp (f a) (fun k => ∏ p ∈ s, f p k)
      (hf a) (periodic_prod s f hf)



private lemma joint {x y z : ℕ} (S T : Finset ℕ) (k : ℕ) :
    V x y z S k * V x y z T k =
      ∏ p ∈ S ∪ T, if p ∈ S ∩ T then loc x y z p k * loc x y z p k else loc x y z p k := by
  unfold V
  rw [← Finset.prod_union_inter]
  have he : (S ∪ T).filter (· ∈ S ∩ T) = S ∩ T := by ext; simp; tauto
  conv_lhs =>
    rhs
    rw [← he, Finset.prod_filter]
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  split <;> simp

private lemma full_moment {x y z : ℕ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    {S T : Finset ℕ} (hs : ∀ p ∈ S, Good x y z p) (ht : ∀ p ∈ T, Good x y z p) :
    (∑ k ∈ range (period (S ∪ T)), V x y z S k * V x y z T k) =
    (period (S ∪ T) : ℝ) * (if S = T then W S else 0) := by
  let f (p k : ℕ) :=
    if p ∈ S ∩ T then loc x y z p k * loc x y z p k else loc x y z p k
  have hf (p k : ℕ) : f p (k % p) = f p k := by simp [f, loc]
  have hu : ∀ p ∈ S ∪ T, Good x y z p := fun p h =>
    (mem_union.mp h).elim (hs p) (ht p)
  simp_rw [joint]
  rw [factor_sum (S ∪ T) hu f hf]
  by_cases e : S = T
  · rw [if_pos e]
    subst T
    rw [union_idempotent, show (period S : ℝ) = ∏ p ∈ S, (p : ℝ) by simp [period],
      W, ← Finset.prod_mul_distrib]
    refine prod_congr rfl fun p hp => ?_
    simp only [f, if_pos (mem_inter.mpr ⟨hp, hp⟩)]
    exact (moments hxy hxz hyz (hs p hp)).2
  · rw [if_neg e, mul_zero]
    obtain ⟨p,hp,hq⟩ : ∃ p ∈ S ∪ T, p ∉ S ∩ T := by
      by_contra! h
      exact e (Finset.ext fun p => ⟨fun h' => (mem_inter.mp (h p
        (mem_union.mpr (Or.inl h')))).2, fun h' => (mem_inter.mp (h p
        (mem_union.mpr (Or.inr h')))).1⟩)
    apply Finset.prod_eq_zero hp
    simp only [f, if_neg hq]
    exact (moments hxy hxz hyz (hu p hp)).1

private lemma interval (g : ℕ → ℝ) (d : ℕ) (hd : 0 < d)
    (hper : ∀ k, g (k % d) = g k) (hle : ∀ k, g k ≤ 1)
    (b : ℝ) (hb : 0 ≤ b) (h : ∑ k ∈ range d, g k = (d:ℝ)*b) (n : ℕ) :
    ∑ k ∈ range n, g k ≤ (n:ℝ) * b + d := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < d
    · calc
        _ ≤ ∑ _k ∈ range n, (1:ℝ) := sum_le_sum fun k _ => hle k
        _ = (n:ℝ) := by simp
        _ ≤ (d:ℝ) := by exact_mod_cast hn.le
        _ ≤ _ := le_add_of_nonneg_left (by positivity)
    have ht (k : ℕ) : g (d+k) = g k := by
      calc g (d+k) = g ((d+k)%d) := (hper _).symm
           _ = _ := by rw [Nat.add_mod_left, hper]
    have hi := ih (n-d) (by omega)
    calc
      _ = ∑ k ∈ range (d + (n-d)), g k := by rw [Nat.add_sub_of_le (by omega : d ≤ n)]
      _ = (d:ℝ)*b + ∑ k ∈ range (n-d), g k := by simp only [sum_range_add, h, ht]
      _ ≤ _ := by rw [Nat.cast_sub (by omega : d ≤ n)] at hi; linarith



private lemma corr {x y z : ℕ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    {K : ℕ} {S T : Finset ℕ} (hs : ∀ p ∈ S, Good x y z p)
    (ht : ∀ p ∈ T, Good x y z p) (hS : period S ≤ K^3) (hT : period T ≤ K^3)
    (N : ℕ) :
    (∑ k ∈ range N, V x y z S k * V x y z T k) ≤
      N * (if S = T then W S else 0) + (K:ℝ)^6 := by
  have hu : ∀ p ∈ S ∪ T, Good x y z p := fun p h =>
    (mem_union.mp h).elim (hs p) (ht p)
  have hper (k : ℕ) :
      V x y z S (k % period (S ∪ T)) * V x y z T (k % period (S ∪ T)) =
        V x y z S k * V x y z T k := by
    simp only [joint, loc]
    refine prod_congr rfl fun p hp => ?_
    rw [Nat.mod_mod_of_dvd k (show p ∣ period (S ∪ T) from dvd_prod_of_mem (fun t => t) hp)]
  have bound {R : Finset ℕ} (hr : ∀ p ∈ R, Good x y z p) (k : ℕ) :
      |V x y z R k| ≤ 1 := by
    rw [V, Finset.abs_prod]
    exact prod_le_one (fun _ _ => abs_nonneg _) (fun p hp => loc_bound (hr p hp) k)
  have hle (k : ℕ) : V x y z S k * V x y z T k ≤ 1 := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_one₀ (bound hs _) (abs_nonneg _) (bound ht _)
  have hw : 0 ≤ if S = T then W S else 0 := by
    split
    · exact prod_nonneg fun p h => wt_nonnegative (hs p h).2.1
    · exact le_rfl
  apply (interval (fun k => V x y z S k * V x y z T k) _ (period_pos hu) hper hle _
    hw (full_moment hxy hxz hyz hs ht) N).trans
  apply add_le_add_right
  have he : period (S ∪ T) * period (S ∩ T) = period S * period T := prod_union_inter
  have hi : 0 < period (S ∩ T) := period_pos (fun p h => hs p (mem_inter.mp h).1)
  have hb : period (S ∪ T) ≤ K^6 := calc
    _ ≤ period (S ∪ T) * period (S ∩ T) := Nat.le_mul_of_pos_right _ hi
    _ = _ := he
    _ ≤ K^3 * K^3 := Nat.mul_le_mul hS hT
    _ = _ := by ring
  exact_mod_cast hb

private lemma avoid {k p x : ℕ} (hp : p.Prime) (hx : x < p) (hl : p ≤ k)
    (h : (k+1+x).Prime) : k % p ≠ p-1-x := by
  intro he
  have hd : p ∣ k+1+x := by
    refine ⟨k/p+1, ?_⟩
    rw [mul_add, mul_one]
    have := Nat.mod_add_div k p
    omega
  rcases h.eq_one_or_self_of_dvd p hd with h1 | h2
  · exact hp.ne_one h1
  · omega

private def hits (x y z N : ℕ) : Finset ℕ :=
  (range N).filter fun k => (k+x).Prime ∧ (k+y).Prime ∧ (k+z).Prime

private lemma sift {x y z : ℕ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (K : ℕ) (D : Finset (Finset ℕ))
    (hg : ∀ S ∈ D, ∀ p ∈ S, Good x y z p ∧ p ≤ K)
    (hp : ∀ S ∈ D, period S ≤ K^3) (hd : D.card ≤ K^3) (N : ℕ) :
    let Y := ∑ S ∈ D, W S
    ((hits x y z N).card : ℝ) * Y^2 ≤
      N * Y + (K:ℝ)^12 + (K+1:ℝ)*Y^2 := by
  intro Y
  let a := (range N).filter fun k => K ≤ k ∧ k+1 ∈ hits x y z N
  have cover : hits x y z N ⊆ range (K+1) ∪ a.image (· + 1) := by
    intro i hi
    have hiN := mem_range.mp (mem_filter.mp hi).1
    by_cases he : i < K+1
    · exact mem_union_left _ (mem_range.mpr he)
    · have he' : i-1+1=i := by omega
      exact mem_union_right _ (mem_image.mpr ⟨i-1, mem_filter.mpr ⟨mem_range.mpr (by omega),
        by omega, he'.symm ▸ hi⟩, he'⟩)
  have hc : ((hits x y z N).card : ℝ) ≤ (K+1:ℝ) + a.card := by
    have h' := (card_le_card cover).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_image_le (s := a) (f := fun i : ℕ => i+1)) _))
    rw [card_range] at h'
    exact_mod_cast h'
  let F := fun k => ∑ S ∈ D, V x y z S k
  have hF (k : ℕ) (hk : k ∈ a) : F k = Y := by
    obtain ⟨_,hk',hm⟩ := mem_filter.mp hk
    obtain ⟨h1,h2,h3⟩ := (mem_filter.mp hm).2
    refine sum_congr rfl fun S hs => prod_congr rfl fun p hp' => ?_
    obtain ⟨⟨pp,_,hx,hy,hz⟩,le⟩ := hg S hs p hp'
    rw [loc, if_neg]
    simpa only [bad, mem_insert, mem_singleton, not_or] using
      And.intro (avoid pp hx (le.trans hk') h1)
        (And.intro (avoid pp hy (le.trans hk') h2) (avoid pp hz (le.trans hk') h3))
  have hdc : (D.card : ℝ) ≤ (K:ℝ)^3 := by exact_mod_cast hd
  have hb : (a.card : ℝ) * Y^2 ≤ (N:ℝ)*Y + (K:ℝ)^12 := by
    calc
      _ = ∑ k ∈ a, F k ^ 2 := by
        rw [sum_congr rfl (show ∀ k ∈ a, F k ^ 2 = Y ^ 2 from
          fun k hk => by rw [hF k hk]), sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ range N, F k ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
      _ = ∑ S ∈ D, ∑ T ∈ D, ∑ k ∈ range N, V x y z S k * V x y z T k := by
        simp only [F, sq, sum_mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_comm
      _ ≤ ∑ S ∈ D, ∑ T ∈ D, ((N:ℝ) * (if S = T then W S else 0) + (K:ℝ)^6) := by
        refine sum_le_sum fun S hs => sum_le_sum fun T ht => ?_
        exact corr hxy hxz hyz (fun p h => (hg S hs p h).1) (fun p h => (hg T ht p h).1)
          (hp _ hs) (hp _ ht) N
      _ = (N:ℝ)*Y + (D.card:ℝ) * ((D.card:ℝ) * (K:ℝ)^6) := by
        simp only [sum_add_distrib, ← mul_sum, sum_ite_eq, sum_const, nsmul_eq_mul]
        congr 1
        rw [show (∑ S ∈ D, if S ∈ D then W S else 0) = Y from
          sum_congr rfl fun S hs => if_pos hs]
      _ ≤ (N:ℝ)*Y + (K:ℝ)^3 * ((K:ℝ)^3 * (K:ℝ)^6) := by gcongr
      _ = _ := by ring
  have hh := mul_le_mul_of_nonneg_right hc (sq_nonneg Y)
  linarith only [hh,hb]



private abbrev Triple := Fin 3 → ℕ
private def vals (F K : ℕ) := (Icc 1 K).filter fun a => a.Coprime F
private def box (F K : ℕ) : Finset Triple := Fintype.piFinset fun _ => vals F K
private def size (t : Triple) : ℕ := ∏ i, t i
private def supp (t : Triple) := (size t).primeFactors
private def mass (t : Triple) : ℝ := (size t : ℝ)⁻¹
private def fiber (F K : ℕ) (S : Finset ℕ) := (box F K).filter fun t => supp t = S
private def B (F K : ℕ) (S : Finset ℕ) := ∑ t ∈ fiber F K S, mass t

private lemma mem_box {F K : ℕ} {t : Triple} :
    t ∈ box F K ↔ ∀ i, (1 ≤ t i ∧ t i ≤ K) ∧ (t i).Coprime F := by
  simp only [box, vals, Fintype.mem_piFinset, mem_filter, mem_Icc]

private lemma size_pos {F K : ℕ} {t : Triple} (h : t ∈ box F K) : 0 < size t :=
  prod_pos fun i _ => (mem_box.mp h i).1.1

private lemma size_le {F K : ℕ} {t : Triple} (h : t ∈ box F K) : size t ≤ K^3 := by
  calc
    _ ≤ ∏ _i : Fin 3, K := by
      unfold size
      exact prod_le_prod (fun _ _ => Nat.zero_le _) fun i _ => (mem_box.mp h i).1.2
    _ = _ := by simp

private lemma find_factor {p : ℕ} (hp : p.Prime) (t : Triple) (hd : p ∣ size t) :
    ∃ i, p ∣ t i := by
  by_contra! hn
  exact (hp.coprime_iff_not_dvd.mp
    (Nat.Coprime.prod_right (fun i _ => hp.coprime_iff_not_dvd.mpr (hn i)))) hd

private lemma supp_bounds {F K : ℕ} {t : Triple} (ht : t ∈ box F K) {p : ℕ}
    (hp : p ∈ supp t) : p.Prime ∧ ¬ p ∣ F ∧ p ≤ K := by
  obtain ⟨pp,hd,_⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨i,hi⟩ := find_factor pp t hd
  obtain ⟨⟨lo,le⟩,hc⟩ := mem_box.mp ht i
  exact ⟨pp, pp.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left hi hc),
    (Nat.le_of_dvd lo hi).trans le⟩

private def pushP (p : ℕ) (u : Fin 3 × Triple) : Triple :=
  Function.update u.2 u.1 (p * u.2 u.1)

private lemma size_push (p : ℕ) (u : Fin 3 × Triple) :
    size (pushP p u) = p * size u.2 := by
  unfold size pushP
  rw [prod_update_of_mem (mem_univ _), mul_assoc]
  congr 1
  rw [Finset.sdiff_singleton_eq_erase, Finset.mul_prod_erase _ _ (mem_univ _)]

private lemma pullP {F K p : ℕ} {S : Finset ℕ} (pp : p.Prime) (hp : p ∈ S)
    (t : Triple) (ht : t ∈ fiber F K S) :
    ∃ u ∈ univ ×ˢ (fiber F K S ∪ fiber F K (S.erase p)), pushP p u = t := by
  obtain ⟨ht,he⟩ := mem_filter.mp ht
  obtain ⟨i,hi⟩ := find_factor pp t (Nat.mem_primeFactors.mp (he.symm ▸ hp : p ∈ supp t)).2.1
  obtain ⟨a,ha⟩ := hi
  let v := Function.update t i a
  have hv : v ∈ box F K := by
    apply mem_box.mpr
    intro j
    by_cases e : j = i
    · subst j
      have h := mem_box.mp ht i
      have hd : a ∣ t i := ⟨p, by rw [ha, mul_comm]⟩
      have hpos : 0 < a := Nat.pos_of_ne_zero fun az => by
        rw [az,mul_zero] at ha
        exact (Nat.ne_of_gt h.1.1) ha
      simpa only [v, Function.update_self] using
        And.intro (And.intro (show 1 ≤ a from hpos) ((Nat.le_of_dvd h.1.1 hd).trans h.1.2))
          (Nat.Coprime.of_dvd_left hd h.2)
    · simpa only [v, Function.update_of_ne e] using mem_box.mp ht j
  have ev : pushP p (i,v) = t := by
    simp only [pushP, v, Function.update_self, Function.update_idem, ← ha, Function.update_eq_self]
  have hsup : S = insert p (supp v) := by
    calc
      S = (size (pushP p (i,v))).primeFactors := by rw [ev]; exact he.symm
      _ = _ := by
        rw [size_push, Nat.primeFactors_mul pp.ne_zero (size_pos hv).ne', pp.primeFactors]
        simp [supp]
  refine ⟨(i,v), mem_product.mpr ⟨mem_univ _, ?_⟩, ev⟩
  by_cases hm : p ∈ supp v
  · rw [insert_eq_of_mem hm] at hsup
    exact mem_union_left _ (mem_filter.mpr ⟨hv, hsup.symm⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨hv, by rw [hsup, erase_insert hm]⟩)

private lemma mass_nn (t : Triple) : 0 ≤ mass t := by unfold mass; positivity

private lemma box_step {F K p : ℕ} {S : Finset ℕ} (pp : p.Prime) (hp : p ∈ S) :
    (p:ℝ) * B F K S ≤ 3 * (B F K S + B F K (S.erase p)) := by
  let E := fiber F K S ∪ fiber F K (S.erase p)
  let U : Finset (Fin 3 × Triple) := univ ×ˢ E
  have hc : fiber F K S ⊆ U.image (pushP p) := fun t ht =>
    mem_image.mpr (pullP pp hp t ht)
  have pn : (p:ℝ) ≠ 0 := by exact_mod_cast pp.ne_zero
  calc
    _ = ∑ t ∈ fiber F K S, (p:ℝ) * mass t := mul_sum ..
    _ ≤ ∑ t ∈ U.image (pushP p), (p:ℝ) * mass t :=
      sum_le_sum_of_subset_of_nonneg hc (fun _ _ _ => mul_nonneg (by positivity) (mass_nn _))
    _ ≤ ∑ t ∈ U.image (pushP p), ∑ u ∈ U with pushP p u = t, mass u.2 := by
      refine sum_le_sum fun t ht => ?_
      obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
      have e : (p:ℝ) * mass (pushP p u) = mass u.2 := by
        rw [mass, size_push, Nat.cast_mul, mul_inv, mul_inv_cancel_left₀ pn, mass]
      rw [e]
      exact single_le_sum (f := fun u : Fin 3 × Triple => mass u.2)
        (fun _ _ => mass_nn _) (mem_filter.mpr ⟨hu,rfl⟩)
    _ = ∑ u ∈ U, mass u.2 := sum_fiberwise_of_maps_to
      (fun u hu => mem_image_of_mem (pushP p) hu) _
    _ = 3 * ∑ t ∈ E, mass t := by simp [U, sum_product]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 3)
      unfold E B
      rw [← sum_union_inter]
      exact le_add_of_nonneg_right (sum_nonneg fun _ _ => mass_nn _)

private lemma box_mass (F K : ℕ) (S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime ∧ 6 < p) :
    B F K S ≤ W S := by
  induction S using Finset.induction_on with
  | empty =>
    have hsub : fiber F K ∅ ⊆ {fun _ => 1} := by
      intro t ht
      obtain ⟨hb,he⟩ := mem_filter.mp ht
      have hone := (Nat.primeFactors_eq_empty.mp he).resolve_left (size_pos hb).ne'
      exact mem_singleton.mpr (funext fun i => prod_eq_one_iff.mp hone i (mem_univ _))
    calc
      _ ≤ ∑ t ∈ ({fun _ => 1} : Finset Triple), mass t :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => mass_nn _)
      _ = _ := by simp [mass,size,W]
  | @insert p S h ih =>
    obtain ⟨pp, h6⟩ := hs p (mem_insert_self ..)
    have h6' : (6:ℝ) < p := by exact_mod_cast h6
    have hi := ih (fun q hq => hs q (mem_insert_of_mem hq))
    have hh := box_step (F := F) (K := K) pp (mem_insert_self p S)
    rw [erase_insert h] at hh
    rw [show W (insert p S) = wt p * W S from prod_insert h, wt, div_mul_eq_mul_div]
    apply (le_div_iff₀ (by linarith : 0 < (p:ℝ)-3)).mpr
    linarith only [hi, hh]


private def family (F K : ℕ) := (box F K).image supp

private lemma family_cover {F K : ℕ} {S : Finset ℕ} (hs : S ∈ family F K) :
    period S ≤ K^3 ∧ ∀ p ∈ S, p.Prime ∧ ¬ p ∣ F ∧ p ≤ K := by
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hs
  exact ⟨(Nat.le_of_dvd (size_pos ht) (Nat.prod_primeFactors_dvd (size t))).trans
    (size_le ht), fun p hp => supp_bounds ht hp⟩

private lemma family_card (F K : ℕ) : (family F K).card ≤ K^3 := by
  have hv : (vals F K).card ≤ K := by
    apply (card_le_card (filter_subset ..)).trans
    rw [Nat.card_Icc]
    omega
  apply card_image_le.trans
  simp only [box, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
  exact Nat.pow_le_pow_left hv _

private lemma total_weight (F K : ℕ)
    (h : ∀ p : ℕ, p.Prime → ¬ p ∣ F → 6 < p) :
    (∑ i ∈ vals F K, (i:ℝ)⁻¹)^3 ≤ ∑ S ∈ family F K, W S := by
  calc
    _ = ∏ _i : Fin 3, ∑ j ∈ vals F K, (j:ℝ)⁻¹ := by simp
    _ = ∑ t ∈ box F K, mass t := by
      rw [prod_univ_sum (κ := fun _ : Fin 3 => ℕ) (fun _ => vals F K)
        (fun _ i => (i:ℝ)⁻¹)]
      refine sum_congr rfl fun t _ => ?_
      simp [mass, size]
    _ = ∑ S ∈ family F K, B F K S := (sum_fiberwise_of_maps_to
      (fun t ht => mem_image_of_mem supp ht) mass).symm
    _ ≤ _ := by
      apply sum_le_sum
      intro S hS
      apply box_mass
      intro p hp
      obtain ⟨pp, hnd, _⟩ := (family_cover hS).2 p hp
      exact ⟨pp, h p pp hnd⟩

private lemma harmonic (l : ℕ) :
    (l:ℝ) / 2 ≤ ∑ i ∈ range (2^l), ((i:ℝ)+1)⁻¹ := by
  induction l with
  | zero => norm_num
  | succ l ih =>
    rw [pow_succ, mul_two, sum_range_add, Nat.cast_succ]
    have h : (1:ℝ)/2 ≤ ∑ i ∈ range (2^l), (((2^l+i:ℕ):ℝ)+1)⁻¹ := by
      calc
        _ = ∑ _i ∈ range (2^l), ((2:ℝ)^l + 2^l)⁻¹ := by
          rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
          field_simp
          ring
        _ ≤ _ := by
          refine sum_le_sum fun i hi => ?_
          have hi' : i + 1 ≤ 2^l := mem_range.mp hi
          apply inv_anti₀ (by positivity)
          have hiR : (i:ℝ) + 1 ≤ 2^l := by exact_mod_cast hi'
          push_cast
          linarith
    linarith

private lemma lower (F l : ℕ) (hF : 0 < F) :
    (l:ℝ)/(2*F) ≤ ∑ i ∈ vals F (F*2^l), (i:ℝ)⁻¹ := by
  let f (k : ℕ) := F*k+1
  have hsub : (range (2^l)).image f ⊆ vals F (F*2^l) := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    have hi' : i+1 ≤ 2^l := mem_range.mp hi
    apply mem_filter.mpr
    refine ⟨mem_Icc.mpr ⟨by unfold f; omega, ?_⟩, ?_⟩
    · apply le_trans _ (Nat.mul_le_mul_left F hi')
      unfold f
      rw [mul_add, mul_one]
      omega
    · unfold f
      rw [Nat.coprime_iff_gcd_eq_one]
      apply Nat.dvd_one.mp
      have h : Nat.gcd (F*i+1) F ∣ F*i := dvd_mul_of_dvd_left (Nat.gcd_dvd_right ..) _
      exact (Nat.dvd_add_iff_right h).mpr (Nat.gcd_dvd_left ..)
  have hinj : Function.Injective f := by
    intro a b e
    exact Nat.eq_of_mul_eq_mul_left hF (Nat.succ.inj e)
  have hf : 0 < (F:ℝ) := by exact_mod_cast hF
  calc
    _ = (l:ℝ)/2 / F := by field_simp
    _ ≤ (∑ i ∈ range (2^l), ((i:ℝ)+1)⁻¹) / F :=
      div_le_div_of_nonneg_right (harmonic l) hf.le
    _ ≤ ∑ i ∈ (range (2^l)).image f, (i:ℝ)⁻¹ := by
      rw [sum_image hinj.injOn, sum_div]
      apply sum_le_sum
      intro i _
      rw [div_eq_mul_inv, ← mul_inv]
      apply (inv_anti₀ (by unfold f; positivity : 0 < (f i:ℝ)))
      unfold f
      have h1 : 1 ≤ (F:ℝ) := by exact_mod_cast hF
      push_cast
      nlinarith
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)



private lemma finish_ineq (N J C F l K Y : ℝ)
    (hf : 1 ≤ F) (hl : 2*F ≤ l) (hk : 2 ≤ K) (hlk : l ≤ K) (hkn : K^12 ≤ N)
    (hj : 0 < J) (hjl : J ≤ 200*l) (hb : (3*(400*F)^3)^2 ≤ J)
    (hc : 0 ≤ C) (hw : (l/(2*F))^3 ≤ Y)
    (hm : C*Y^2 ≤ N*Y + K^12 + (K+1)*Y^2) :
    C^2 * J^5 ≤ N^2 := by
  have hf0 : 0 < F := by linarith
  have hl0 : 0 ≤ l := by linarith
  have hk0 : 0 < K := by linarith
  have hn : 0 ≤ N := le_trans (by positivity) hkn
  let L := (l/(2*F))^3
  have hL : 1 ≤ L := one_le_pow₀ ((le_div_iff₀ (by positivity : 0 < 2*F)).mpr (by linarith))
  have hL' : L ≤ K^3 := by
    apply pow_le_pow_left₀ (by positivity : 0 ≤ l/(2*F))
    apply (div_le_iff₀ (by positivity : 0 < 2*F)).mpr
    nlinarith
  have hY : 1 ≤ Y := hL.trans hw
  have hY0 : 0 < Y := by linarith
  have h1 : C*Y ≤ 2*N + (K+1)*Y := by
    apply le_of_mul_le_mul_right _ hY0
    nlinarith only [hm, hkn, mul_le_mul_of_nonneg_left hY hn]
  have h2 : C*L ≤ 2*N + (K+1)*L := by
    by_cases hh : C ≤ K+1
    · exact (mul_le_mul_of_nonneg_right hh (by linarith : 0 ≤ L)).trans
        (le_add_of_nonneg_left (by positivity))
    · nlinarith only [h1, mul_le_mul_of_nonneg_left hw (by linarith : 0 ≤ C-(K+1))]
  have h3 : (K+1)*L ≤ N := by
    calc
      _ ≤ K^2 * K^3 := mul_le_mul (by nlinarith) hL' (by linarith) (sq_nonneg _)
      _ = K^5 := by ring
      _ ≤ K^12 := pow_le_pow_right₀ (by linarith : 1 ≤ K) (by decide)
      _ ≤ _ := hkn
  have h4 : C * (J/(400*F))^3 ≤ 3*N := by
    have hd : J/(400*F) ≤ l/(2*F) :=
      (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith)
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd 3) hc).trans
      (show C*L ≤ 3*N by linarith)
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity : 0 < (400*F)^3)] at h4
  apply le_of_mul_le_mul_right _ hj
  calc
    C^2 * J^5 * J = (C * J^3)^2 := by ring
    _ ≤ (3*N * (400*F)^3)^2 := pow_le_pow_left₀ (by positivity) h4 _
    _ = N^2 * (3*(400*F)^3)^2 := by ring
    _ ≤ N^2 * J := mul_le_mul_of_nonneg_left hb (sq_nonneg N)



theorem triple_bound (x y z : ℕ) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃ M : ℕ, ∀ N : ℕ, M ≤ N → (hits x y z N).card^2 * (1+Nat.log 2 N)^5 ≤ N^2 := by
  let A := 6+x+y+z
  let F := Nat.factorial A
  have hF : 0 < F := Nat.factorial_pos _
  let R := 200*F + (3*(400*F)^3)^2
  refine ⟨2^R, ?_⟩
  intro N hN
  let j := Nat.log 2 N
  let l := j/100
  let K := F*2^l
  have hN0 : N ≠ 0 := (lt_of_lt_of_le (by positivity : 0 < 2^R) hN).ne'
  have hj : R ≤ j := by
    have hh := Nat.log_mono_right (b := 2) hN
    rwa [Nat.log_pow (by decide : 1 < 2)] at hh
  have hl : 2*F ≤ l := by unfold l; unfold R at hj; omega
  have hjl : 1+j ≤ 200*l := by unfold l at *; omega
  have hlK : l ≤ K :=
    Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_left _ hF)
  have hK : K^12 ≤ N := by
    have ht : F ≤ 2^l := le_trans (by omega : F ≤ l) Nat.lt_two_pow_self.le
    calc
      _ ≤ (2^l * 2^l)^12 := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ ht) _
      _ = 2^((l+l)*12) := by rw [← pow_add, pow_mul]
      _ ≤ 2^j := Nat.pow_le_pow_right (by decide) (by unfold l; omega)
      _ ≤ N := Nat.pow_log_le_self _ hN0
  have large (p : ℕ) (hp : p.Prime) (hd : ¬ p ∣ F) : A < p :=
    lt_of_not_ge fun he => hd (Nat.dvd_factorial hp.pos he)
  have hg : ∀ S ∈ family F K, ∀ p ∈ S, Good x y z p ∧ p ≤ K := by
    intro S hS p hp
    obtain ⟨pp,hnd,hpk⟩ := (family_cover hS).2 p hp
    have h := large p pp hnd
    unfold A at h
    exact ⟨⟨pp, by omega, by omega, by omega, by omega⟩, hpk⟩
  have hm := sift hxy hxz hyz K (family F K) hg (fun S hs => (family_cover hs).1)
    (family_card F K) N
  have hw := (pow_le_pow_left₀ (by positivity) (lower F l hF) 3).trans
    (total_weight F K (fun p pp hnd => by
      have h := large p pp hnd
      unfold A at h
      omega))
  have hbig : (3*(400*F)^3)^2 ≤ 1+j := by unfold R at hj; omega
  have hres := finish_ineq N (1+j) (hits x y z N).card F l K (∑ S ∈ family F K, W S)
    (by exact_mod_cast (show 1 ≤ F from hF)) (by exact_mod_cast hl)
    (by exact_mod_cast (show 2 ≤ K by omega)) (by exact_mod_cast hlK)
    (by exact_mod_cast hK) (by positivity) (by exact_mod_cast hjl) (by exact_mod_cast hbig)
    (by positivity) hw hm
  exact_mod_cast hres

end
end TripleShift

theorem OMA.solution : OMA.R_oeis_a329452_R1_H1_R1.H2 := TripleShift.triple_bound
