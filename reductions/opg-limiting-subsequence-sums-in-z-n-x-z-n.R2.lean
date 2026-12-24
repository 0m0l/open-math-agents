import OMAStatements.S_opg_limiting_subsequence_sums_in_z_n_x_z_n

/-! Prime moduli by finite differences and Schwartz–Zippel. Both endpoints for arbitrary moduli via prefix sums and a block proof of the rank-two Davenport bound. -/

-- Reduction opg-limiting-subsequence-sums-in-z-n-x-z-n.R2 of Few subsequence sums in Z_n x Z_n
-- Credit: @minimumnz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R2

open MvPolynomial Finset

/-- Finite differences strictly drop total degree unless the result is zero.
The induction adds monomials only when cancellation is impossible. -/
lemma difference {R σ : Type} [CommRing R] [IsDomain R] (v : σ → R)
    (f : MvPolynomial σ R) :
    ∃ g : MvPolynomial σ R, (g = 0 ∨ g.totalDegree < f.totalDegree) ∧
      ∀ x : σ → R, eval x g = eval x f - eval (x-v) f := by
  classical
  induction f using MvPolynomial.induction_on'' with
  | C a => exact ⟨0,Or.inl rfl,by simp⟩
  | monomial_add a b f ha hb hf hm =>
    obtain ⟨g,hg,eg⟩ := hf
    obtain ⟨k,hk,ek⟩ := hm
    have hn : coeff a f = 0 := not_not.mp (fun h => ha (Finsupp.mem_support_iff.mpr h))
    have h₁ : f.totalDegree ≤ (monomial a b + f).totalDegree := by
      apply totalDegree_le_of_support_subset
      intro s hs
      have hne : a ≠ s := by rintro rfl; exact mem_support_iff.mp hs hn
      rw [mem_support_iff,coeff_add,coeff_monomial,if_neg hne,zero_add]
      exact mem_support_iff.mp hs
    have h₂ : (monomial a b).totalDegree ≤ (monomial a b + f).totalDegree := by
      apply totalDegree_le_of_support_subset
      intro s hs
      obtain rfl := mem_singleton.mp (support_monomial_subset hs)
      rw [mem_support_iff,coeff_add,hn,add_zero]
      exact mem_support_iff.mp hs
    refine ⟨k+g,?_,fun x => by rw [map_add,ek,eg,map_add,map_add]; ring⟩
    rcases hk with rfl | hk
    · rw [zero_add]
      exact hg.imp_right (fun h => h.trans_le h₁)
    rcases hg with rfl | hg
    · rw [add_zero]
      exact Or.inr (hk.trans_le h₂)
    exact Or.inr ((totalDegree_add k g).trans_lt (max_lt (hk.trans_le h₂) (hg.trans_le h₁)))
  | mul_X f i ih =>
    by_cases h : f = 0
    · exact ⟨0,Or.inl rfl,by simp [h]⟩
    obtain ⟨g,hg,eg⟩ := ih
    refine ⟨g * (X i - C (v i)) + f * C (v i), Or.inr ?_, ?_⟩
    · rw [totalDegree_mul_of_isDomain h (X_ne_zero i),totalDegree_X]
      apply (totalDegree_add _ _).trans_lt
      apply max_lt
      · rcases hg with rfl | hg
        · simp
        apply (totalDegree_mul _ _).trans_lt
        have hl := totalDegree_sub_C_le (X (R := R) i) (v i)
        rw [totalDegree_X] at hl
        omega
      · exact (totalDegree_mul _ _).trans_lt (by rw [totalDegree_C];omega)
    · intro x
      simp only [map_add,map_mul,map_sub,eval_X,eval_C,eg,Pi.sub_apply]
      ring
open MvPolynomial Finset OMA.S_opg_limiting_subsequence_sums_in_z_n_x_z_n

/-- An iterated finite difference of the origin indicator. A zero-free
sequence leaves value one at the origin. Outside its subset sums, the
function vanishes. -/
lemma detect {p k : ℕ} [Fact p.Prime] {ι : Type} (v : ι → Fin k → ZMod p)
    (S : Finset ι) (h : ∀ T ⊆ S, T.Nonempty → ∑ j ∈ T, v j ≠ 0) :
    ∃ f : MvPolynomial (Fin k) (ZMod p), f.totalDegree + S.card ≤ k * (p-1) ∧
      eval 0 f = 1 ∧ ∀ x, eval x f ≠ 0 → ∃ T ⊆ S, ∑ j ∈ T, v j = x := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    let g (i : Fin k) : MvPolynomial (Fin k) (ZMod p) := 1 - X i ^ (p-1)
    have hdeg (i : Fin k) : (g i).totalDegree ≤ p-1 := by
      exact (totalDegree_sub _ _).trans (by simp [totalDegree_X_pow])
    have hp := (Fact.out : p.Prime).two_le
    refine ⟨∏ i, g i, ?_, ?_, ?_⟩
    · rw [card_empty,add_zero]
      apply (totalDegree_finsetProd _ _).trans
      simpa using sum_le_card_nsmul univ (fun i => (g i).totalDegree) (p-1) (fun i _ => hdeg i)
    · simp [map_prod,g,zero_pow (show p-1 ≠ 0 by omega)]
    · intro x hx
      refine ⟨∅,Subset.rfl,?_⟩
      rw [sum_empty]
      funext i
      by_contra hne
      have hz : x i ≠ 0 := Ne.symm hne
      rw [map_prod] at hx
      exact hx (prod_eq_zero (mem_univ i) (by simp [g,ZMod.pow_card_sub_one_eq_one hz]))
  | @insert i S hi ih =>
    obtain ⟨f,hdeg,hf,hs⟩ := ih (fun T ht => h T (ht.trans (subset_insert i S)))
    obtain ⟨g,hg,eg⟩ := difference (v i) f
    have hv : eval (0-v i) f = 0 := by
      by_contra hn
      obtain ⟨T,ht,he⟩ := hs (0-v i) hn
      apply h (insert i T) (insert_subset_insert _ ht) (insert_nonempty _ _)
      rw [sum_insert (fun h => hi (ht h)),he]
      abel
    have he0 : eval 0 g = 1 := by rw [eg,hv,sub_zero,hf]
    have hn : g ≠ 0 := fun e => by simp [e] at he0
    have hl := hg.resolve_left hn
    refine ⟨g, by rw [card_insert_of_notMem hi];omega, he0, ?_⟩
    intro x hx
    by_cases hz : eval x f = 0
    · have hw : eval (x-v i) f ≠ 0 := by
        intro hw
        rw [eg,hz,hw,sub_zero] at hx
        exact hx rfl
      obtain ⟨T,ht,he⟩ := hs (x-v i) hw
      refine ⟨insert i T,insert_subset_insert i ht,?_⟩
      rw [sum_insert (fun h => hi (ht h)),he]
      abel
    · obtain ⟨T,ht,he⟩ := hs x hz
      exact ⟨T,ht.trans (subset_insert _ _),he⟩

lemma sum_polynomial {p l : ℕ} [Fact p.Prime] (a : Fin l → ZMod p × ZMod p)
    (h : 0 ∉ subseqSums a) (S : Finset (Fin l)) :
    ∃ f : MvPolynomial (Fin 2) (ZMod p), f.totalDegree + S.card ≤ 2 * (p-1) ∧
      eval 0 f = 1 ∧ ∀ x, eval x f ≠ 0 →
        ∃ T ⊆ S, ∑ j ∈ T, a j = (x 0,x 1) := by
  let v (i : Fin l) : Fin 2 → ZMod p := ![(a i).1,(a i).2]
  have proj (T : Finset (Fin l)) :
      ∑ i ∈ T, a i = ((∑ i ∈ T, v i) 0, (∑ i ∈ T, v i) 1) := by
    ext <;> simp [v,Finset.sum_apply,Prod.fst_sum,Prod.snd_sum]
  have hfree (T) (_ : T ⊆ S) (ht : T.Nonempty) : ∑ j ∈ T, v j ≠ 0 := by
    intro hz
    apply h
    exact mem_image.mpr ⟨T,mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),ht⟩,
      by rw [proj,hz];rfl⟩
  obtain ⟨f,hf,he,hs⟩ := detect v S hfree
  refine ⟨f,hf,he,fun x hx => ?_⟩
  obtain ⟨T,ht,ht'⟩ := hs x hx
  exact ⟨T,ht,by rw [proj,ht']⟩
open MvPolynomial Finset OMA.S_opg_limiting_subsequence_sums_in_z_n_x_z_n
open scoped NNRat

lemma zero_count {p : ℕ} [Fact p.Prime] {f : MvPolynomial (Fin 2) (ZMod p)} (hf : f ≠ 0) :
    (univ.filter fun x => eval x f = 0).card ≤ f.totalDegree * p := by
  have h := schwartz_zippel_totalDegree hf (univ : Finset (ZMod p))
  rw [Fintype.piFinset_univ,card_univ,ZMod.card] at h
  have hp := (Fact.out : p.Prime).pos
  have hc : 0 < (p : ℚ≥0) := by exact_mod_cast hp
  have hh := (div_le_div_iff₀ (pow_pos hc 2) hc).mp h
  rw [pow_two,← mul_assoc] at hh
  exact_mod_cast (le_of_mul_le_mul_right hh hc)

/-- The full lower bound for a prime modulus, including both endpoints
of the allowed interval for the extra length. -/
lemma prime_count {p t : ℕ} (hp : p.Prime)
    (a : Fin (p - 1 + t) → ZMod p × ZMod p) (h : 0 ∉ subseqSums a) :
    p * (t + 1) ≤ (subseqSums a).card + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨f,hf,he,hs⟩ := sum_polynomial a h univ
  rw [card_univ,Fintype.card_fin] at hf
  let B := univ.filter fun x => eval x f ≠ 0
  have hb : B.card ≤ (insert 0 (subseqSums a)).card := by
    apply card_le_card_of_injOn (fun x => (x 0,x 1))
    · intro x hx
      obtain ⟨T,ht,ht'⟩ := hs x (mem_filter.mp hx).2
      rcases T.eq_empty_or_nonempty with e | e
      · rw [e,sum_empty] at ht'
        exact mem_insert.mpr (Or.inl ht'.symm)
      · exact mem_insert.mpr (Or.inr (mem_image.mpr ⟨T,mem_filter.mpr
          ⟨mem_powerset.mpr ht,e⟩,ht'⟩))
    · intro x _ y _ hxy
      funext i
      have hx : x 0 = y 0 ∧ x 1 = y 1 := Prod.mk.inj hxy
      fin_cases i
      · exact hx.1
      · exact hx.2
  rw [card_insert_of_notMem h] at hb
  have hne : f ≠ 0 := fun hz => by simp [hz] at he
  have hz := zero_count hne
  have hcard := card_filter_add_card_filter_not (s := univ) (fun x => eval x f = 0)
  rw [card_univ,Fintype.card_fun,ZMod.card,Fintype.card_fin] at hcard
  change (univ.filter fun x => eval x f = 0).card + B.card = p^2 at hcard
  have hl : f.totalDegree + (t+1) ≤ p := by have := hp.two_le; omega
  nlinarith [Nat.mul_le_mul_left p hl]

open Finset OMA.S_opg_limiting_subsequence_sums_in_z_n_x_z_n

lemma special_size {n t : ℕ} (hn : 1 ≤ n) (ht : t ≤ n-1) :
    (subseqSums (special n t)).card + 1 = n * (t+1) := by
  let I := (univ : Finset (Fin (n-1+t))).filter (fun i => i.val < n-1)
  let J := (univ : Finset (Fin (n-1+t))).filter (fun i => ¬ i.val < n-1)
  have ni : I.card ≤ n-1 := by
    apply le_trans _ (le_of_eq (card_range (n-1)))
    apply card_le_card_of_injOn Fin.val
    · exact fun i hi => mem_range.mpr (mem_filter.mp hi).2
    · exact Fin.val_injective.injOn
  have nj : J.card ≤ t := by
    apply le_trans _ (le_of_eq (card_range t))
    apply card_le_card_of_injOn (fun i => i.val - (n-1))
    · intro i hi
      have := (mem_filter.mp hi).2
      exact mem_range.mpr (by dsimp; omega)
    · intro i hi j hj he
      have := (mem_filter.mp hi).2
      have := (mem_filter.mp hj).2
      apply Fin.ext
      dsimp only at he
      omega
  have ns : I.card + J.card = n-1+t := by
    unfold I J
    rw [card_filter_add_card_filter_not,card_univ,Fintype.card_fin]
  let R := (range n) ×ˢ (range (t+1))
  let e (w : ℕ × ℕ) : ZMod n × ZMod n := (w.1,w.2)
  have inj : Set.InjOn e (↑R : Set (ℕ × ℕ)) := by
    have : NeZero n := ⟨by omega⟩
    rintro ⟨i,j⟩ hi ⟨k,l⟩ hk he
    simp only [R,mem_coe,mem_product,mem_range] at hi hk
    have ha : (i : ZMod n) = k ∧ (j : ZMod n) = l := Prod.mk.inj he
    have hb := congrArg ZMod.val ha.1
    have hc := congrArg ZMod.val ha.2
    rw [ZMod.val_natCast_of_lt hi.1,ZMod.val_natCast_of_lt hk.1] at hb
    rw [ZMod.val_natCast_of_lt (by omega : j < n),
      ZMod.val_natCast_of_lt (by omega : l < n)] at hc
    exact Prod.ext hb hc
  have calcSum (U V : Finset (Fin (n-1+t))) (hu : U ⊆ I) (hv : V ⊆ J) :
      ∑ i ∈ U ∪ V, special n t i = e (U.card,V.card) := by
    have dis : Disjoint U V := disjoint_left.mpr fun _ h h' =>
      (mem_filter.mp (hv h')).2 (mem_filter.mp (hu h)).2
    have hU : ∑ i ∈ U, special n t i = ∑ _ ∈ U, ((1,0) : ZMod n × ZMod n) :=
      sum_congr rfl fun i hi => if_pos (mem_filter.mp (hu hi)).2
    have hV : ∑ i ∈ V, special n t i = ∑ _ ∈ V, ((0,1) : ZMod n × ZMod n) :=
      sum_congr rfl fun i hi => if_neg (mem_filter.mp (hv hi)).2
    rw [sum_union dis,hU,hV]
    ext <;> simp [e]
  have eq : subseqSums (special n t) = (R.erase (0,0)).image e := by
    ext w
    constructor
    · intro hw
      obtain ⟨D,hD,rfl⟩ := mem_image.mp hw
      let U := D.filter (fun i => i.val < n-1)
      let V := D.filter (fun i => ¬ i.val < n-1)
      have hu : U ⊆ I := filter_subset_filter _ (subset_univ _)
      have hv : V ⊆ J := filter_subset_filter _ (subset_univ _)
      have hd : U ∪ V = D := filter_union_filter_not_eq _ _
      have he := calcSum U V hu hv
      rw [hd] at he
      refine mem_image.mpr ⟨(U.card,V.card),mem_erase.mpr ⟨?_,?_⟩,he.symm⟩
      · have hp := card_pos.mpr (mem_filter.mp hD).2
        have hs : U.card + V.card = D.card := card_filter_add_card_filter_not (s := D) (fun i => i.val < n-1)
        intro h
        obtain ⟨h1,h2⟩ := Prod.mk.inj h
        omega
      · have hu' := card_le_card hu
        have hv' := card_le_card hv
        exact mem_product.mpr ⟨mem_range.mpr (by dsimp;omega), mem_range.mpr (by dsimp;omega)⟩
    · intro hw
      obtain ⟨⟨u,v⟩,h,rfl⟩ := mem_image.mp hw
      simp only [mem_erase,R,mem_product,mem_range,ne_eq,Prod.mk.injEq] at h
      obtain ⟨U,hu,heu⟩ := exists_subset_card_eq (s := I) (n := u) (by omega)
      obtain ⟨V,hv,hev⟩ := exists_subset_card_eq (s := J) (n := v) (by omega)
      refine mem_image.mpr ⟨U ∪ V,mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),?_⟩,?_⟩
      · apply card_pos.mp
        have := card_le_card (show U ⊆ U ∪ V from subset_union_left)
        have := card_le_card (show V ⊆ U ∪ V from subset_union_right)
        omega
      · rw [calcSum U V hu hv,heu,hev]
  have hz : (0,0) ∈ R := mem_product.mpr ⟨mem_range.mpr hn, mem_range.mpr (by simp)⟩
  rw [eq,card_image_of_injOn (inj.mono (erase_subset _ _)),card_erase_add_one hz]
  simp [R]

open Finset

lemma vector_zero {k p : ℕ} {ι : Type} (hp : p.Prime) (S : Finset ι)
    (v : ι → Fin k → ZMod p) (hc : k * (p-1) < S.card) :
    ∃ T ⊆ S, T.Nonempty ∧ ∑ i ∈ T, v i = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  by_contra! hn
  obtain ⟨_,hd,_⟩ := detect v S hn
  omega

lemma prime_pair {p : ℕ} {ι : Type} (hp : p.Prime) (S : Finset ι)
    (a b : ι → ℕ) (hc : 2 * (p-1) < S.card) :
    ∃ T ⊆ S, T.Nonempty ∧ p ∣ ∑ i ∈ T, a i ∧ p ∣ ∑ i ∈ T, b i := by
  let v (i : ι) : Fin 2 → ZMod p := ![a i,b i]
  obtain ⟨T,ht,hn,he⟩ := vector_zero hp S v hc
  refine ⟨T, ht, hn, ?_, ?_⟩
  · rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sum]
    simpa [Finset.sum_apply,v] using congrFun he 0
  · rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sum]
    simpa [Finset.sum_apply,v] using congrFun he 1

/-- Tag every point with a 1 to force a multiple of p points.
If the resulting block has size 2p, split it into two zero sums. -/
lemma short_block {p : ℕ} {ι : Type} (hp : p.Prime) (S : Finset ι)
    (a b : ι → ℕ) (hc : 3 * (p-1) < S.card) :
    ∃ T ⊆ S, T.Nonempty ∧ T.card ≤ p ∧ p ∣ ∑ i ∈ T, a i ∧ p ∣ ∑ i ∈ T, b i := by
  classical
  obtain ⟨D,hD,hcard⟩ := exists_subset_card_eq (s:=S) (n:=3*(p-1)+1) hc
  let v (i : ι) : Fin 3 → ZMod p := ![a i,b i,1]
  obtain ⟨T,ht,hn,he⟩ := vector_zero hp D v (by omega)
  have ha : p ∣ ∑ i ∈ T, a i := by
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sum]
    simpa [Finset.sum_apply,v] using congrFun he 0
  have hb : p ∣ ∑ i ∈ T, b i := by
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sum]
    simpa [Finset.sum_apply,v] using congrFun he 1
  have hd : p ∣ T.card := by
    rw [← ZMod.natCast_eq_zero_iff]
    simpa [Finset.sum_apply,v] using congrFun he 2
  have hs := ht.trans hD
  by_cases hsmall : T.card ≤ p
  · exact ⟨T,hs,hn,hsmall,ha,hb⟩
  have htwo : T.card = 2*p := by
    obtain ⟨c, hc'⟩ := hd
    have : c < 3 := by
      by_contra! h
      have hmul := Nat.mul_le_mul_left p h
      have hsize := card_le_card ht
      have hp2 := hp.two_le
      omega
    interval_cases c <;> simp_all only [mul_zero,mul_one] <;> omega
  obtain ⟨D',hd',hcard'⟩ := exists_subset_card_eq (s:=T) (n:=2*(p-1)+1) (by omega)
  obtain ⟨U,hu,hne,hua,hub⟩ := prime_pair hp D' a b (by omega)
  have hut := hu.trans hd'
  by_cases hu' : U.card ≤ p
  · exact ⟨U,hut.trans hs,hne,hu',hua,hub⟩
  have hle := card_le_card hu
  have hdiff := card_sdiff_of_subset hut
  refine ⟨T \ U,sdiff_subset.trans hs,card_pos.mp (by omega),by omega,?_,?_⟩
  · exact (Nat.dvd_add_left hua).mp (by rw [sum_sdiff hut];exact ha)
  · exact (Nat.dvd_add_left hub).mp (by rw [sum_sdiff hut];exact hb)

lemma many_blocks {p : ℕ} {ι : Type} (hp : p.Prime) (a b : ι → ℕ)
    (k : ℕ) (S : Finset ι) (hc : k*p + 2*(p-1) < S.card) :
    ∃ B : Finset (Finset ι), B.card = k + 1 ∧ (↑B : Set (Finset ι)).PairwiseDisjoint id ∧
      ∀ T ∈ B, T ⊆ S ∧ T.Nonempty ∧ p ∣ ∑ i ∈ T, a i ∧ p ∣ ∑ i ∈ T, b i := by
  classical
  induction k generalizing S with
  | zero =>
    obtain ⟨T,ht,hn,ha,hb⟩ := prime_pair hp S a b (by simpa using hc)
    refine ⟨{T},by simp,by simp,?_⟩
    simpa using And.intro ht (And.intro hn (And.intro ha hb))
  | succ k ih =>
    rw [Nat.succ_mul] at hc
    obtain ⟨U,hu,hn,hsize,ha,hb⟩ := short_block hp S a b (by omega)
    obtain ⟨B,hcB,hdis,hB⟩ := ih (S \ U) (by rw [card_sdiff_of_subset hu];omega)
    have hd (T) (ht : T ∈ B) : Disjoint U T := disjoint_sdiff.mono_right (hB T ht).1
    have hout : U ∉ B := by
      intro h
      obtain ⟨u,hu'⟩ := hn
      exact disjoint_left.mp (hd U h) hu' hu'
    refine ⟨insert U B,by rw [card_insert_of_notMem hout,hcB],?_,?_⟩
    · rw [coe_insert, Set.pairwiseDisjoint_insert]
      exact ⟨hdis,fun T ht _ => hd T ht⟩
    · intro T ht
      rcases mem_insert.mp ht with rfl | ht
      · exact ⟨hu,hn,ha,hb⟩
      · exact ⟨(hB T ht).1.trans sdiff_subset, (hB T ht).2⟩
open Finset

lemma combine_blocks {ι : Type} [DecidableEq ι] {p m : ℕ} (a : ι → ℕ)
    (D : Finset (Finset ι)) (hd : (↑D : Set (Finset ι)).PairwiseDisjoint id)
    (hp : ∀ T ∈ D, p ∣ ∑ i ∈ T, a i) (hm : m ∣ ∑ T ∈ D, (∑ i ∈ T, a i) / p) :
    p*m ∣ ∑ i ∈ D.biUnion id, a i := by
  rw [sum_biUnion hd]
  convert mul_dvd_mul_left p hm using 1 <;> try rfl
  rw [Finset.mul_sum]
  exact sum_congr rfl fun T ht => (Nat.mul_div_cancel' (hp T ht)).symm

/-- Every sequence of 2n−1 pairs modulo n has a nonempty zero sum. -/
lemma davenport (n : ℕ) (hn : 0 < n) : ∀ (ι : Type) (S : Finset ι) (a b : ι → ℕ),
    2*(n-1) < S.card → ∃ T ⊆ S, T.Nonempty ∧ n ∣ ∑ i ∈ T, a i ∧ n ∣ ∑ i ∈ T, b i := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro ι S a b hc
    by_cases hone : n = 1
    · subst n
      exact ⟨S,Subset.rfl,card_pos.mp (by omega),one_dvd _,one_dvd _⟩
    let p := n.minFac
    have hp : p.Prime := Nat.minFac_prime hone
    obtain ⟨m,hnm⟩ : p ∣ n := Nat.minFac_dvd n
    have hm : 0 < m := Nat.pos_of_ne_zero fun hz => by rw [hz,mul_zero] at hnm;omega
    have hp2 := hp.two_le
    have hlt : m < n := by nlinarith
    have hneed : 2*(m-1)*p + 2*(p-1) < S.card := by
      have hmp : (m-1)*p+p = n := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (show 1 ≤ m from hm),mul_comm,← hnm]
      rw [mul_assoc]
      omega
    obtain ⟨B,hcB,hdis,hB⟩ := many_blocks hp a b (2*(m-1)) S hneed
    obtain ⟨D,hD,hne,ha,hb⟩ := ih m hlt hm (Finset ι) B
      (fun T => (∑ i ∈ T, a i)/p) (fun T => (∑ i ∈ T, b i)/p) (by omega)
    have hd : (↑D : Set (Finset ι)).PairwiseDisjoint id :=
      fun _ hr _ hs => hdis (hD hr) (hD hs)
    rw [hnm]
    refine ⟨D.biUnion id,biUnion_subset.mpr (fun T ht => (hB T (hD ht)).1),?_,
      combine_blocks a D hd (fun T ht => (hB T (hD ht)).2.2.1) ha,
      combine_blocks b D hd (fun T ht => (hB T (hD ht)).2.2.2) hb⟩
    obtain ⟨T,ht⟩ := hne
    exact biUnion_nonempty.mpr ⟨T,ht,(hB T (hD ht)).2.1⟩
open Finset OMA.S_opg_limiting_subsequence_sums_in_z_n_x_z_n

lemma full_count {n l : ℕ} (hn : 1 ≤ n) (hl : 2*(n-1) ≤ l)
    (a : Fin l → ZMod n × ZMod n) (h : 0 ∉ subseqSums a) :
    n * n ≤ (subseqSums a).card + 1 := by
  have : NeZero n := ⟨by omega⟩
  suffices univ ⊆ insert 0 (subseqSums a) by
    simpa [card_insert_of_notMem h,Fintype.card_prod,ZMod.card] using card_le_card this
  intro y _
  by_cases hy : y = 0
  · exact mem_insert.mpr (Or.inl hy)
  let w : Option (Fin l) → ZMod n × ZMod n := Option.elim' (-y) a
  obtain ⟨T,_,hne,hx,hz⟩ := davenport n hn (Option (Fin l)) univ
    (fun i => (w i).1.val) (fun i => (w i).2.val)
    (by simp only [card_univ,Fintype.card_option,Fintype.card_fin];omega)
  rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sum] at hx hz
  simp only [ZMod.natCast_zmod_val] at hx hz
  have hw : ∑ i ∈ T, w i = 0 := by
    ext
    · rw [Prod.fst_sum];exact hx
    · rw [Prod.snd_sum];exact hz
  have hsum : ∑ i ∈ eraseNone T, a i = if none ∈ T then y else 0 := by
    have he (i) : Option.elim' 0 a i = w i + if none = i then y else 0 := by
      cases i <;> simp [w,Option.elim']
    rw [sum_eraseNone]
    simp_rw [he]
    rw [sum_add_distrib,hw,zero_add]
    simp
  have hsome : (eraseNone T).Nonempty := by
    by_cases ht : none ∈ T
    · rw [if_pos ht] at hsum
      by_contra! he
      exact hy (by rw [← hsum,he,sum_empty])
    · obtain ⟨i,hi⟩ := hne
      cases i with
      | none => exact (ht hi).elim
      | some j => exact ⟨j,by simpa using hi⟩
  have hmem : (if none ∈ T then y else 0) ∈ subseqSums a :=
    mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),hsome⟩,hsum⟩
  split at hmem
  · exact mem_insert_of_mem hmem
  · exact (h hmem).elim

lemma length_count {n l : ℕ} (a : Fin l → ZMod n × ZMod n) (h : 0 ∉ subseqSums a) :
    l ≤ (subseqSums a).card := by
  let f (i : Fin l) := ∑ j ∈ Iic i, a j
  have hne {i j : Fin l} (hij : i < j) : f i ≠ f j := by
    intro he
    have hs : Iic i ⊆ Iic j := Iic_subset_Iic.mpr hij.le
    have hd : (Iic j \ Iic i).Nonempty := ⟨j,mem_sdiff.mpr ⟨mem_Iic.mpr le_rfl,
      fun hh => hij.not_ge (mem_Iic.mp hh)⟩⟩
    apply h
    refine mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),hd⟩,?_⟩
    refine add_right_cancel (b := f i) ?_
    rw [zero_add]
    exact (sum_sdiff (f:=a) hs).trans he.symm
  apply le_trans (le_of_eq (show l = (univ : Finset (Fin l)).card by simp))
  apply card_le_card_of_injOn f
  · intro i _
    exact mem_image.mpr ⟨Iic i,mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),
      ⟨i,mem_Iic.mpr le_rfl⟩⟩,rfl⟩
  · intro i _ j _ he
    exact le_antisymm (le_of_not_gt fun hh => hne hh he.symm) (le_of_not_gt fun hh => hne hh he)
open OMA.S_opg_limiting_subsequence_sums_in_z_n_x_z_n

/-- Interior lengths at proper prime powers. -/
def H1 : Prop := ∀ n t : ℕ, 1 < n → IsPrimePow n → ¬ n.Prime → 0 < t → t < n-1 →
    ∀ a : Fin (n-1+t) → ZMod n × ZMod n, 0 ∉ subseqSums a →
      n*(t+1) ≤ (subseqSums a).card + 1

/-- Interior lengths at moduli with multiple distinct prime divisors. -/
def H2 : Prop := ∀ n t : ℕ, 1 < n → ¬ IsPrimePow n → 0 < t → t < n-1 →
    ∀ a : Fin (n-1+t) → ZMod n × ZMod n, 0 ∉ subseqSums a →
      n*(t+1) ≤ (subseqSums a).card + 1

theorem main : H1 → H2 → type_of% @OMA.S_opg_limiting_subsequence_sums_in_z_n_x_z_n.main := by
  intro h1 h2 n t hn ht a ha
  have hs := special_size hn ht
  suffices n*(t+1) ≤ (subseqSums a).card + 1 by omega
  by_cases hp : n.Prime
  · exact prime_count hp a ha
  by_cases hzero : t = 0
  · have := length_count a ha
    rw [show n*(t+1) = n by simp [hzero]]
    omega
  by_cases htop : t = n-1
  · rw [show t+1 = n by omega]
    exact full_count hn (by omega) a ha
  by_cases hpow : IsPrimePow n
  · exact h1 n t (by omega) hpow hp (by omega) (by omega) a ha
  · exact h2 n t (by omega) hpow (by omega) (by omega) a ha
end OMA.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R2
