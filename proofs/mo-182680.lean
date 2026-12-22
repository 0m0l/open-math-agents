import OMAStatements.S_mo_182680

open scoped BigOperators
open OMA.S_mo_182680 Finset.HasAntidiagonal
namespace IntegralCheck
abbrev EA (I : Type*) := ExteriorAlgebra ℂ (I → ℂ)
noncomputable def gen {I : Type*} [Fintype I] [DecidableEq I] (i : I) : EA I := ExteriorAlgebra.ι ℂ (Pi.basisFun ℂ I i)
noncomputable def W {I : Type*} [Fintype I] [DecidableEq I] (l : List I) : EA I := (l.map gen).prod
noncomputable def coeff {I : Type*} [Fintype I] [LinearOrder I] (s : Finset I) : EA I →ₗ[ℂ] ℂ :=
  (Finsupp.lapply s).comp (Pi.basisFun ℂ I).ExteriorAlgebra.repr.toLinearMap
@[simp] lemma W_nil {I : Type*} [Fintype I] [DecidableEq I] : W ([] : List I) = 1 := rfl
@[simp] lemma W_cons {I : Type*} [Fintype I] [DecidableEq I] (i : I) (l : List I) : W (i :: l) = gen i * W l := rfl
lemma W_append {I : Type*} [Fintype I] [DecidableEq I] (l m : List I) : W (l ++ m) = W l * W m := by simp [W,List.prod_append]
lemma W_tuple {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ} (f : Fin n → I) :
    W (List.ofFn f) = ExteriorAlgebra.ιMulti ℂ n (fun i => Pi.basisFun ℂ I (f i)) := by
  rw [ExteriorAlgebra.ιMulti_apply]; simp only [W, List.map_ofFn]; rfl
lemma gen_swap {I : Type*} [Fintype I] [DecidableEq I] (a b : I) : gen a * gen b = -(gen b * gen a) :=
  eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R := ℂ) _ _)
lemma gen_word {I : Type*} [Fintype I] [DecidableEq I] (a : I) (m : List I) :
    gen a * W m = (-1 : ℂ) ^ m.length • (W m * gen a) := by
  induction m with
  | nil => simp
  | cons b m ih =>
    rw [W_cons, ← mul_assoc, gen_swap, neg_mul, mul_assoc, ih, mul_smul_comm, List.length_cons,
      pow_succ, mul_comm _ (-1 : ℂ), mul_smul, neg_one_smul, mul_assoc]
lemma W_swap {I : Type*} [Fintype I] [DecidableEq I] (l m : List I) :
    W l * W m = (-1 : ℂ) ^ (m.length * l.length) • (W m * W l) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [W_cons, mul_assoc, ih, mul_smul_comm, ← mul_assoc, gen_word, smul_mul_assoc,
      smul_smul, List.length_cons, Nat.mul_succ, pow_add, mul_assoc]
lemma W_dup {I : Type*} [Fintype I] [DecidableEq I] {l : List I} (h : ¬l.Nodup) : W l = 0 := by
  nth_rw 1 [← List.ofFn_get l]; rw [W_tuple]
  have hinj : ¬Function.Injective l.get := fun hi => h (by simpa using List.nodup_ofFn_ofInjective hi)
  simp only [Function.Injective, not_forall] at hinj
  obtain ⟨i, j, hij, hn⟩ := hinj
  exact (ExteriorAlgebra.ιMulti ℂ l.length).map_eq_zero_of_eq _ (congrArg _ hij) hn
lemma sort_eq {I : Type*} [LinearOrder I] {l : List I} (h : l.SortedLT) : l.toFinset.sort (· ≤ ·) = l := by
  apply List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (Finset.pairwise_sort _ _) h.sortedLE.pairwise
  apply List.perm_of_nodup_nodup_toFinset_eq (Finset.sort_nodup _ _) h.nodup
  simp
lemma coeff_sorted {I : Type*} [Fintype I] [LinearOrder I] (l : List I) (h : l.SortedLT) (s : Finset I) :
    coeff s (W l) = if l.toFinset = s then 1 else 0 := by
  have hw : W l = (Pi.basisFun ℂ I).ExteriorAlgebra l.toFinset := by
    rw [ExteriorAlgebra.basis_apply]
    change W l = ExteriorAlgebra.ιMulti ℂ l.toFinset.card (fun i => Pi.basisFun ℂ I (l.toFinset.orderEmbOfFin rfl i))
    rw [← W_tuple, List.ofFn_eq_map, Finset.listMap_orderEmbOfFin_finRange, sort_eq h]
  rw [hw]; simp [coeff, Module.Basis.repr_self, Finsupp.single_apply]
lemma W_perm {A I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {l m : List A} (h : l.Perm m) (f : A → I) (g : A → J) :
    ∃ c : ℂ, W (l.map f) = c • W (m.map f) ∧ W (l.map g) = c • W (m.map g) := by
  induction h with
  | nil => exact ⟨1, by simp⟩
  | cons x _ ih => obtain ⟨c, hf, hg⟩ := ih; exact ⟨c, by simp [hf,hg]⟩
  | swap x y l =>
    refine ⟨-1, ?_, ?_⟩ <;> simp only [List.map_cons, W_cons, ← mul_assoc, neg_one_smul, gen_swap (f y) (f x), gen_swap (g y) (g x), neg_mul]
  | trans _ _ ih jh =>
    obtain ⟨c, hf, hg⟩ := ih; obtain ⟨d, hf', hg'⟩ := jh
    exact ⟨c*d, by simp only [hf,hg,hf',hg',smul_smul,and_self]⟩
lemma W_norm {I : Type*} [Fintype I] [LinearOrder I] (l : List I) :
    W l = coeff l.toFinset (W l) • W (l.toFinset.sort (· ≤ ·)) := by
  by_cases hd : l.Nodup
  · have hp := List.perm_of_nodup_nodup_toFinset_eq hd (l.toFinset.sort_nodup (· ≤ ·)) (by simp)
    obtain ⟨c, hc, _⟩ := W_perm hp id id
    simp only [List.map_id] at hc
    have h : coeff l.toFinset (W l) = c := by rw [hc, map_smul, coeff_sorted _ (Finset.sortedLT_sort _)]; simp
    rw [h]; exact hc
  · simp [W_dup hd]
lemma coeff_wrong {I : Type*} [Fintype I] [LinearOrder I] {l : List I} {s : Finset I} (h : l.toFinset ≠ s) :
    coeff s (W l) = 0 := by
  rw [W_norm l, map_smul, coeff_sorted _ (Finset.sortedLT_sort _)]
  simp [h]
lemma listImage {A B : Type*} [DecidableEq A] [DecidableEq B] (l : List A) (f : A → B) :
    (l.map f).toFinset = l.toFinset.image f := by ext; simp
lemma coeff_embed {I J : Type*} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]
    {f : I → J} (hf : StrictMono f) (l : List I) (s : Finset I) : coeff (s.image f) (W (l.map f)) = coeff s (W l) := by
  by_cases hd : l.Nodup
  · let m := l.toFinset.sort (· ≤ ·)
    have hm : m.SortedLT := Finset.sortedLT_sort _
    have hp : l.Perm m := List.perm_of_nodup_nodup_toFinset_eq hd (l.toFinset.sort_nodup (· ≤ ·)) (by simp [m])
    obtain ⟨c, h1, h2⟩ := W_perm hp f id
    simp only [List.map_id] at h2
    have hmf : (m.map f).SortedLT := by
      apply List.Pairwise.sortedLT
      rw [List.pairwise_map]
      exact hm.pairwise.imp (fun h => hf h)
    have he : m.toFinset.image f = s.image f ↔ m.toFinset = s := ⟨fun h => Finset.image_injective hf.injective h, congrArg _⟩
    rw [h1, h2, map_smul, map_smul, coeff_sorted _ hmf, coeff_sorted _ hm]
    simp only [listImage, he]
  · have h : ¬(l.map f).Nodup := fun h => hd (List.Nodup.of_map f h)
    simp [W_dup hd, W_dup h]
lemma coeff_blocks {I : Type*} [Fintype I] [LinearOrder I] {l m : List I} {s t : Finset I}
    (cross : ∀ i ∈ l.toFinset ∪ s, ∀ j ∈ m.toFinset ∪ t, i < j) :
    coeff (s ∪ t) (W l * W m) = coeff s (W l) * coeff t (W m) := by
  let a := l.toFinset.sort (· ≤ ·)
  let b := m.toFinset.sort (· ≤ ·)
  have ha : a.SortedLT := Finset.sortedLT_sort _
  have hb : b.SortedLT := Finset.sortedLT_sort _
  have hab : (a ++ b).SortedLT := by
    apply List.Pairwise.sortedLT
    rw [List.pairwise_append]
    exact ⟨ha.pairwise, hb.pairwise, fun i hi j hj => cross i (by simp [a] at hi; simp [hi]) j (by simp [b] at hj; simp [hj])⟩
  have H : l.toFinset ∪ m.toFinset = s ∪ t ↔ l.toFinset = s ∧ m.toFinset = t := by
    constructor
    · intro e
      have h₀ : ∀ i, i ∈ l.toFinset ∪ s → i ∉ m.toFinset ∪ t := fun i hi hj => (lt_irrefl i) (cross i hi i hj)
      refine ⟨Finset.ext (fun i => ⟨fun hi => ?_, fun hi => ?_⟩), Finset.ext (fun i => ⟨fun hi => ?_, fun hi => ?_⟩)⟩
      · have hh : i ∈ s ∪ t := e ▸ (Finset.mem_union_left _ hi)
        exact (Finset.mem_union.mp hh).resolve_right (fun ht => h₀ i (Finset.mem_union_left _ hi) (Finset.mem_union_right _ ht))
      · have hh : i ∈ l.toFinset ∪ m.toFinset := e.symm ▸ (Finset.mem_union_left _ hi)
        exact (Finset.mem_union.mp hh).resolve_right (fun ht => h₀ i (Finset.mem_union_right _ hi) (Finset.mem_union_left _ ht))
      · have hh : i ∈ s ∪ t := e ▸ (Finset.mem_union_right _ hi)
        exact (Finset.mem_union.mp hh).resolve_left (fun ht => h₀ i (Finset.mem_union_right _ ht) (Finset.mem_union_left _ hi))
      · have hh : i ∈ l.toFinset ∪ m.toFinset := e.symm ▸ (Finset.mem_union_right _ hi)
        exact (Finset.mem_union.mp hh).resolve_left (fun ht => h₀ i (Finset.mem_union_left _ ht) (Finset.mem_union_right _ hi))
    · rintro ⟨rfl,rfl⟩; rfl
  conv_lhs => rw [W_norm l, W_norm m]
  change coeff (s ∪ t) ((coeff l.toFinset (W l) • W a) * (coeff m.toFinset (W m) • W b)) = _
  rw [smul_mul_assoc, mul_smul_comm, ← W_append, map_smul, map_smul, coeff_sorted _ hab]
  conv_rhs => rw [W_norm l, W_norm m]
  change _ = coeff s (coeff l.toFinset (W l) • W a) * coeff t (coeff m.toFinset (W m) • W b)
  rw [map_smul,map_smul,coeff_sorted _ ha,coeff_sorted _ hb]
  simp only [List.toFinset_append, a, b, Finset.sort_toFinset, H, smul_eq_mul]
  split_ifs <;> simp_all
lemma W_sign {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ} (f : Fin n → I) (σ : Equiv.Perm (Fin n)) :
    W ((List.finRange n).map (f ∘ σ)) = (((Equiv.Perm.sign σ : ℤ) : ℂ)) • W ((List.finRange n).map f) := by
  simp only [← List.ofFn_eq_map, W_tuple]
  rw [show (fun i => Pi.basisFun ℂ I ((f ∘ ⇑σ) i)) = (fun i => Pi.basisFun ℂ I (f i)) ∘ σ from rfl,
    AlternatingMap.map_perm]
  simp [Units.smul_def, Int.cast_smul_eq_zsmul]
lemma exists_perm {d : ℕ} (l : List (Fin d)) (hl : l.length = d) (hn : l.Nodup) :
    ∃ σ : Equiv.Perm (Fin d), (List.finRange d).map σ = l := by
  let f : Fin d → Fin d := fun i => l.get (i.cast hl.symm)
  have h : List.ofFn f = l := by simpa only [List.ofFn_get] using (List.ofFn_congr hl l.get).symm
  exact ⟨Equiv.ofBijective f ((Finite.injective_iff_bijective).mp (List.nodup_ofFn.mp (h.symm ▸ hn))),
    (List.ofFn_eq_map.symm.trans h)⟩
lemma coeff_top_zero {d : ℕ} (l : List (Fin d)) (h : l.length ≠ d) : coeff Finset.univ (W l) = 0 := by
  by_cases hn : l.Nodup
  · apply coeff_wrong
    intro e
    apply h
    rw [← List.toFinset_card_of_nodup hn, e, Finset.card_univ, Fintype.card_fin]
  · simp [W_dup hn]
lemma coeff_top_perm {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    coeff Finset.univ (W ((List.finRange d).map σ)) = ((Equiv.Perm.sign σ : ℤ) : ℂ) := by
  rw [show ⇑σ = id ∘ ⇑σ from rfl, W_sign]
  simp [coeff_sorted _ (List.sortedLT_finRange _)]
lemma sum_prefix {d n : ℕ} (C : Matrix (Fin d) (Fin d) ℂ) (t : List (Fin d)) (hl : n+t.length = d) :
    (∑ u : Fin n → Fin d, pairWeight C (List.ofFn u) * coeff Finset.univ (W (List.ofFn u ++ t))) =
      ∑ σ : Equiv.Perm (Fin d), if ((List.finRange d).map σ).drop n = t then
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * pairWeight C (((List.finRange d).map σ).take n) else 0 := by
  classical
  let w : Equiv.Perm (Fin d) → List (Fin d) := fun σ => (List.finRange d).map σ
  change _ = ∑ σ, if (w σ).drop n = t then _ else _
  rw [← Finset.sum_filter]
  let a : Finset (Fin n → Fin d) := Finset.univ.filter (fun u => (List.ofFn u ++ t).Nodup)
  have hs : (∑ u : Fin n → Fin d, pairWeight C (List.ofFn u) * coeff Finset.univ (W (List.ofFn u ++ t))) =
      ∑ u ∈ a, pairWeight C (List.ofFn u) * coeff Finset.univ (W (List.ofFn u ++ t)) := by
    symm
    dsimp only [a]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro u _
    split_ifs with h
    · rfl
    · simp [W_dup h]
  rw [hs]
  have P (u : Fin n → Fin d) (hu : u ∈ a) : ∃ σ, w σ = List.ofFn u ++ t := by
    apply exists_perm
    · simpa using hl
    · simpa [a] using hu
  apply Finset.sum_bij (fun u hu => Classical.choose (P u hu))
  · intro u hu
    have e := Classical.choose_spec (P u hu)
    simp [e]
  · intro u hu v hv eq
    have e : List.ofFn u ++ t = List.ofFn v ++ t :=
      (Classical.choose_spec (P u hu)).symm.trans (eq ▸ Classical.choose_spec (P v hv))
    exact List.ofFn_injective (by simpa using e)
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    have len : ((w σ).take n).length = n := by simp only [List.length_take, w, List.length_map, List.length_finRange]; omega
    let u : Fin n → Fin d := fun i => ((w σ).take n).get (i.cast len.symm)
    have eu : List.ofFn u = (w σ).take n := by
      simpa only [List.ofFn_get] using (List.ofFn_congr len ((w σ).take n).get).symm
    have e : List.ofFn u ++ t = w σ := by rw [eu, ← hσ, List.take_append_drop]
    have hu : u ∈ a := by simp [a, e, w, ← List.ofFn_eq_map, List.nodup_ofFn, σ.injective]
    refine ⟨u, hu, ?_⟩
    have hw := (Classical.choose_spec (P u hu)).trans e
    apply Equiv.ext
    exact congrFun (List.ofFn_injective (by simpa only [w, ← List.ofFn_eq_map] using hw))
  · intro u hu
    let σ := Classical.choose (P u hu)
    have e : w σ = List.ofFn u ++ t := Classical.choose_spec (P u hu)
    have et : (w σ).take n = List.ofFn u := by simp [e]
    change _ = ((Equiv.Perm.sign σ : ℤ) : ℂ) * pairWeight C ((w σ).take n)
    rw [et, ← e, coeff_top_perm σ, mul_comm]
lemma sum_cons {A B : Type*} [Fintype A] [AddCommMonoid B] {n : ℕ} (g : (Fin (n+1) → A) → B) :
    ∑ u, g u = ∑ a : A, ∑ u : Fin n → A, g (Fin.cons a u) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => A)).sum_comp g, Fintype.sum_prod_type]
  rfl
noncomputable def quad {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A] (f : A → I) (C : Matrix A A ℂ) :=
  ∑ a, ∑ b, C a b • W [f a, f b]
lemma quad_pow {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A] (f : A → I) (C : Matrix A A ℂ) (k : ℕ) :
    quad f C ^ k = ∑ u : Fin (2*k) → A, pairWeight C (List.ofFn u) • W ((List.ofFn u).map f) := by
  classical
  induction k with
  | zero => simp [List.ofFn_zero, pairWeight]
  | succ k ih =>
    rw [pow_succ', ih, quad]
    let G := fun (u : Fin ((2*k+1)+1) → A) => pairWeight C (List.ofFn u) • W ((List.ofFn u).map f)
    change _ = ∑ u, G u
    rw [sum_cons G]
    have e (a : A) := sum_cons (fun u : Fin (2*k+1) → A => G (Fin.cons a u))
    simp_rw [e]
    rw [Finset.sum_mul]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    simp only [G, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.map_cons, pairWeight,
      W_cons, W_nil, mul_one, mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc, mul_comm (pairWeight C _) (C _ _)]
lemma quad_nil {I : Type*} [Fintype I] [DecidableEq I] {d : ℕ} (f : Fin d → I) (C : Matrix (Fin d) (Fin d) ℂ) (k : ℕ) (h : d < 2*k) : quad f C ^ k = 0 := by
  rw [quad_pow]
  apply Finset.sum_eq_zero
  intro u _
  have hn : ¬ (List.ofFn u).Nodup := by
    intro hn
    have e := Fintype.card_le_of_injective u (List.nodup_ofFn.mp hn)
    simp at e
    omega
  rw [W_dup (fun hm => hn (List.Nodup.of_map f hm)), smul_zero]
lemma quad_comm {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A] (f : A → I) (C : Matrix A A ℂ) (l : List I) : Commute (quad f C) (W l) := by
  unfold quad
  show (∑ a, ∑ b, C a b • W [f a, f b]) * W l = W l * (∑ a, ∑ b, C a b • W [f a, f b])
  simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [W_swap [f a, f b] l]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd]
  rw [Nat.mul_comm l.length 2, pow_mul]
  norm_num
lemma quad_comm_quad {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A] (f g : A → I) (C : Matrix A A ℂ) : Commute (quad f C) (quad g C) := by
  have H (a b : A) : quad f C * W [g a, g b] = W [g a, g b] * quad f C := quad_comm f C _
  show quad f C * quad g C = quad g C * quad f C
  change quad f C * (∑ a, ∑ b, C a b • W [g a, g b]) = (∑ a, ∑ b, C a b • W [g a, g b]) * quad f C
  simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, H]
noncomputable def fact (k : ℕ) : ℂ := (Nat.factorial k : ℂ)⁻¹
lemma fact_choose (i j : ℕ) : fact (i+j) * ((i+j).choose i : ℂ) = fact i * fact j := by
  have H := Nat.choose_mul_factorial_mul_factorial (show i ≤ i+j by omega)
  rw [Nat.add_sub_cancel_left] at H
  have h : (↑((i+j).choose i) : ℂ) * (↑(i.factorial) : ℂ) * (↑(j.factorial) : ℂ) = ↑((i+j).factorial) := by exact_mod_cast H
  unfold fact
  field_simp [Nat.factorial_ne_zero]
  simpa [mul_comm, mul_left_comm, mul_assoc] using h
noncomputable def Expo {A : Type*} [Ring A] [Algebra ℂ A] (K : ℕ) (x : A) := ∑ k ∈ Finset.range (K+1), fact k • x^k
lemma exp_split {A : Type*} [Ring A] [Algebra ℂ A] (x y : A) (h : Commute x y) (K : ℕ)
    (hx : ∀ k, K < k → x ^ k = 0) (hy : ∀ k, K < k → y ^ k = 0) : Expo (2*K) (x+y) = Expo K x * Expo K y := by
  let r := Finset.range (K+1)
  let R := Finset.range (2*K+1)
  let g : ℕ × ℕ → ℕ := fun p => p.1 + p.2
  let w : ℕ × ℕ → A := fun p => (fact p.1 * fact p.2) • (x^p.1 * y^p.2)
  have hw : ∀ p ∈ r ×ˢ r, g p ∈ R := by
    intro p hp
    simp only [r, R, Finset.mem_product, Finset.mem_range, g] at hp ⊢
    omega
  have eh : Expo K x * Expo K y = ∑ p ∈ r ×ˢ r, w p := by
    rw [Finset.sum_product]
    unfold Expo
    simp only [r, w]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [eh, ← Finset.sum_fiberwise_of_maps_to hw]
  unfold Expo
  apply Finset.sum_congr rfl
  intro k hk
  rw [h.add_pow', Finset.smul_sum]
  have hsub : ((r ×ˢ r).filter fun p => g p = k) ⊆ antidiagonal k := by
    intro p hp
    exact mem_antidiagonal.mpr (Finset.mem_filter.mp hp).2
  calc
    _ = ∑ p ∈ antidiagonal k, w p := by
      apply Finset.sum_congr rfl
      intro p hp
      have e : p.1+p.2=k := mem_antidiagonal.mp hp
      rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
      change _ = (fact p.1 * fact p.2) • _
      rw [← e, fact_choose]
    _ = _ := by
      symm
      apply Finset.sum_subset hsub
      intro p hp hn
      have H : p.1+p.2=k := mem_antidiagonal.mp hp
      have J : K < p.1 ∨ K < p.2 := by
        simp only [Finset.mem_filter, Finset.mem_product, r, Finset.mem_range, g, H, and_true] at hn
        omega
      rcases J with v | v
      · simp [w, hx _ v]
      · simp [w, hy _ v]
lemma expo_comm {A : Type*} [Ring A] [Algebra ℂ A] (K : ℕ) (x y : A) (h : Commute x y) : Commute (Expo K x) y := by
  have H k : x^k * y = y * x^k := h.pow_left k
  show Expo K x * y = y * Expo K x
  unfold Expo
  simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, H]
noncomputable def expandE {I : Type*} [Fintype I] [DecidableEq I] {d : ℕ} (f : Fin d → I) (C : Matrix (Fin d) (Fin d) ℂ) (K : ℕ) (t : List (Fin d)) : EA I :=
  ∑ k ∈ Finset.range (K+1), ∑ u : Fin (2*k) → Fin d, (fact k * pairWeight C (List.ofFn u)) • W ((List.ofFn u ++ t).map f)
lemma expo_append {I : Type*} [Fintype I] [DecidableEq I] {d : ℕ} (f : Fin d → I) (C : Matrix (Fin d) (Fin d) ℂ) (K : ℕ) (t : List (Fin d)) :
    Expo K (quad f C) * W (t.map f) = expandE f C K t := by
  unfold Expo expandE
  simp only [Finset.sum_mul, quad_pow, Finset.smul_sum, smul_mul_assoc, smul_smul, List.map_append, W_append]
noncomputable def topExp {d : ℕ} (C : Matrix (Fin d) (Fin d) ℂ) (K : ℕ) (t : List (Fin d)) : ℂ :=
  coeff Finset.univ (Expo K (quad id C) * W t)
lemma top_eval {d : ℕ} (C : Matrix (Fin d) (Fin d) ℂ) (K : ℕ) (t : List (Fin d))
    (ht : t.length ≤ d) (hk : (d-t.length)/2 ≤ K) :
    topExp C K t = if (d-t.length)%2 ≠ 0 then 0 else
      let r := (d-t.length)/2
      fact r * ∑ σ : Equiv.Perm (Fin d), if ((List.finRange d).map σ).drop (2*r) = t then
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * pairWeight C (((List.finRange d).map σ).take (2*r)) else 0 := by
  classical
  unfold topExp
  have e : Expo K (quad id C) * W t = expandE id C K t := by simpa only [List.map_id] using expo_append id C K t
  rw [e]
  simp only [expandE, List.map_id, map_sum, map_smul, smul_eq_mul]
  split_ifs with h
  · apply Finset.sum_eq_zero
    intro k _
    apply Finset.sum_eq_zero
    intro u _
    rw [coeff_top_zero, mul_zero]
    simp only [List.length_append, List.length_ofFn]
    omega
  · let r := (d-t.length)/2
    have hr : 2*r+t.length = d := by dsimp [r]; omega
    rw [Finset.sum_eq_single_of_mem r (Finset.mem_range.mpr (by omega))]
    · simp only [mul_assoc, ← Finset.mul_sum]
      rw [sum_prefix C t hr]
    · intro k _ hn
      apply Finset.sum_eq_zero
      intro u _
      rw [coeff_top_zero, mul_zero]
      simp only [List.length_append, List.length_ofFn]
      omega

def supp {N : ℕ} (s t : Finset (Mode N)) : Finset (Generator N) :=
  Finset.univ.image (auxIndex 0) ∪ Finset.univ.image (auxIndex 1) ∪ s.image (physIndex 0) ∪ t.image (physIndex 1)
lemma valAux {N : ℕ} (i : Fin 2) (a : Aux N) : (auxIndex i a).val = a.val + (N*N*4)*i.val := rfl
lemma valPhys {N : ℕ} (i : Fin 2) (a : Mode N) : (physIndex i a).val = 2*(N*N*4) + (a.val + (N*N*2)*i.val) := rfl
lemma aux_mono {N : ℕ} (i : Fin 2) : StrictMono (auxIndex (N:=N) i) := by
  intro a b h
  have hi : a.val < b.val := h
  change (auxIndex i a).val < (auxIndex i b).val
  rw [valAux,valAux]; omega
lemma phys_mono {N : ℕ} (i : Fin 2) : StrictMono (physIndex (N:=N) i) := by
  intro a b h
  have hi : a.val < b.val := h
  change (physIndex i a).val < (physIndex i b).val
  rw [valPhys,valPhys]; omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
lemma block4 {N : ℕ} (u v : List (Aux N)) (p q : List (Mode N)) (s t : Finset (Mode N)) :
    coeff (supp s t) (W (u.map (auxIndex 0)) * (W (v.map (auxIndex 1)) *
      (W (p.map (physIndex 0)) * W (q.map (physIndex 1))))) =
      coeff Finset.univ (W u) * (coeff Finset.univ (W v) * (coeff s (W p) * coeff t (W q))) := by
  have hr {A : Type} [DecidableEq A] {l : List A} {f : A → Generator N} {S : Finset A} {i} :
      i ∈ (l.map f).toFinset ∪ S.image f → ∃ a, f a = i := by
    rw [listImage, ← Finset.image_union]
    exact fun h => let ⟨a,_,ha⟩ := Finset.mem_image.mp h; ⟨a,ha⟩
  have A (i) (h : i ∈ (u.map (auxIndex 0)).toFinset ∪ Finset.univ.image (auxIndex 0)) : i.val < N*N*4 := by
    obtain ⟨a,rfl⟩ := hr (f := auxIndex (N:=N) 0) h
    simpa only [valAux, Fin.val_zero, mul_zero, add_zero] using a.isLt
  have B (i) (h : i ∈ (v.map (auxIndex 1)).toFinset ∪ Finset.univ.image (auxIndex 1)) : N*N*4 ≤ i.val ∧ i.val < 2*(N*N*4) := by
    obtain ⟨a,rfl⟩ := hr (f := auxIndex (N:=N) 1) h
    have ha := a.isLt
    simp only [valAux, Fin.val_one, mul_one]
    omega
  have P (i) (h : i ∈ (p.map (physIndex 0)).toFinset ∪ s.image (physIndex 0)) : 2*(N*N*4) ≤ i.val ∧ i.val < 2*(N*N*4)+N*N*2 := by
    obtain ⟨a,rfl⟩ := hr (f := physIndex (N:=N) 0) h
    have ha := a.isLt
    simp only [valPhys, Fin.val_zero, mul_zero, add_zero]
    omega
  have Q (i) (h : i ∈ (q.map (physIndex 1)).toFinset ∪ t.image (physIndex 1)) : 2*(N*N*4)+N*N*2 ≤ i.val := by
    obtain ⟨a,rfl⟩ := hr (f := physIndex (N:=N) 1) h
    simp only [valPhys, Fin.val_one, mul_one]
    omega
  have e3 := coeff_blocks (l := p.map (physIndex 0)) (m := q.map (physIndex 1)) (s := s.image (physIndex 0)) (t := t.image (physIndex 1))
    (fun i hi j hj => show i.val < j.val from lt_of_lt_of_le (P i hi).2 (Q j hj))
  have e2 := coeff_blocks (l := v.map (auxIndex 1)) (m := p.map (physIndex 0) ++ q.map (physIndex 1))
    (s := Finset.univ.image (auxIndex 1)) (t := s.image (physIndex 0) ∪ t.image (physIndex 1)) (by
    intro i hi j hj
    have h := (B i hi).2
    simp only [List.toFinset_append, Finset.mem_union] at hj
    change i.val < j.val
    rcases hj with (hp | hq) | (hp | hq)
    · have h' := (P j (Finset.mem_union_left _ hp)).1; omega
    · have h' := Q j (Finset.mem_union_left _ hq); omega
    · have h' := (P j (Finset.mem_union_right _ hp)).1; omega
    · have h' := Q j (Finset.mem_union_right _ hq); omega)
  have e1 := coeff_blocks (l := u.map (auxIndex 0)) (m := (v.map (auxIndex 1) ++ p.map (physIndex 0)) ++ q.map (physIndex 1))
    (s := Finset.univ.image (auxIndex 0)) (t := Finset.univ.image (auxIndex 1) ∪ (s.image (physIndex 0) ∪ t.image (physIndex 1))) (by
    intro i hi j hj
    have h := A i hi
    simp only [List.toFinset_append, Finset.mem_union] at hj
    change i.val < j.val
    rcases hj with ((hb | hp) | hq) | (hb | hp | hq)
    · have h' := (B j (Finset.mem_union_left _ hb)).1; omega
    · have h' := (P j (Finset.mem_union_left _ hp)).1; omega
    · have h' := Q j (Finset.mem_union_left _ hq); omega
    · have h' := (B j (Finset.mem_union_right _ hb)).1; omega
    · have h' := (P j (Finset.mem_union_right _ hp)).1; omega
    · have h' := Q j (Finset.mem_union_right _ hq); omega)
  simp only [W_append, mul_assoc] at e1 e2
  unfold supp
  simp only [Finset.union_assoc]
  rw [e1, e2, e3]
  rw [coeff_embed (aux_mono 0), coeff_embed (aux_mono 1), coeff_embed (phys_mono 0), coeff_embed (phys_mono 1)]

abbrev Choice (N : ℕ) := Site N → Option (Fin 2 × Fin 2)
abbrev Entry (N : ℕ) := Site N × (Fin 2 × Fin 2)
def entries {N : ℕ} (c : Choice N) : List (Entry N) := (List.finRange (N*N)).filterMap (fun x => (c x).map (Prod.mk x))
def m0 {N : ℕ} (e : Entry N) := modeEquiv N (e.1, e.2.1)
def m1 {N : ℕ} (e : Entry N) := modeEquiv N (e.1, e.2.2)
def modes {N : ℕ} (s : Finset (Mode N)) := (List.finRange (N*N*2)).filter (fun p => decide (p ∈ s))
lemma modes_sorted {N : ℕ} (s : Finset (Mode N)) : (modes s).SortedLT := by
  apply List.Pairwise.sortedLT
  exact (List.sortedLT_finRange _).pairwise.filter _
@[simp] lemma modes_fs {N : ℕ} (s : Finset (Mode N)) : (modes s).toFinset = s := by ext p; simp [modes]
lemma modes_len {N : ℕ} (s : Finset (Mode N)) : (modes s).length = s.card := by
  rw [← List.toFinset_card_of_nodup (modes_sorted s).nodup, modes_fs]
lemma mem_entries {N : ℕ} (c : Choice N) (e : Entry N) : e ∈ entries c ↔ c e.1 = some e.2 := by
  simp only [entries, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨x,hx⟩; cases h : c x <;> simp_all
    subst e; exact h
  · intro h; exact ⟨e.1, by simp [h]⟩
lemma entries_sorted {N : ℕ} (c : Choice N) : (entries c).Pairwise (fun e f => e.1 < f.1) := by
  unfold entries
  rw [List.pairwise_filterMap]
  apply (List.sortedLT_finRange _).pairwise.imp
  intro x y h e he f hf
  cases hx : c x <;> cases hy : c y <;> simp_all
  subst e; subst f; exact h
lemma m_lt {N : ℕ} {x y : Site N} (h : x < y) (p q : Fin 2) : modeEquiv N (x,p) < modeEquiv N (y,q) := by
  change (p.val + 2 * x.val) < (q.val + 2 * y.val)
  simp only [Fin.lt_def] at h
  omega
lemma pick_sorted {N : ℕ} (c : Choice N) (l : Bool) : ((entries c).map (if l then m1 else m0)).SortedLT := by
  apply List.Pairwise.sortedLT
  rw [List.pairwise_map]
  apply (entries_sorted c).imp
  intro e f h
  cases l <;> exact m_lt h _ _
def fiber {N : ℕ} (s : Finset (Mode N)) (x : Site N) := s.filter (fun p => ((modeEquiv N).symm p).1 = x)
lemma pick_fiber {N : ℕ} (c : Choice N) (x : Site N) (l : Bool) :
    fiber ((entries c).map (if l then m1 else m0)).toFinset x =
      (c x).elim ∅ (fun pq => {modeEquiv N (x, if l then pq.2 else pq.1)}) := by
  ext p
  simp only [fiber, Finset.mem_filter, List.mem_toFinset, List.mem_map, mem_entries]
  constructor
  · rintro ⟨⟨⟨y,pq⟩,he,rfl⟩,h⟩
    cases l <;> simp_all [m0, m1]
  · intro h
    cases e : c x with
    | none => simp [e] at h
    | some pq =>
      have hp : p = modeEquiv N (x, if l then pq.2 else pq.1) := by simpa [e] using h
      cases l <;> subst p <;> exact ⟨⟨(x,pq), e, rfl⟩, by simp⟩
lemma fs_ext_fiber {N : ℕ} (s t : Finset (Mode N)) (h : ∀ x, fiber s x = fiber t x) : s = t := by
  ext p
  simpa [fiber] using Finset.ext_iff.mp (h ((modeEquiv N).symm p).1) p
lemma fiber_encode {N : ℕ} (x : Site N) (s : Finset (Mode N)) (h : (fiber s x).card = 1) :
    ∃ p : Fin 2, fiber s x = {modeEquiv N (x,p)} := by
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp h
  have hx : ((modeEquiv N).symm i).1 = x := (Finset.mem_filter.mp (show i ∈ fiber s x by simp [hi])).2
  have hv : modeEquiv N (x, ((modeEquiv N).symm i).2) = i := by
    calc
      _ = modeEquiv N ((modeEquiv N).symm i) := by rw [← hx] <;> rfl
      _ = i := Equiv.apply_symm_apply _ _
  exact ⟨((modeEquiv N).symm i).2, hv.symm ▸ hi⟩
def paired {N : ℕ} (s t : Finset (Mode N)) := ∀ x : Site N, (fiber s x).card = (fiber t x).card ∧ (fiber s x).card ≤ 1
lemma paired_choice {N : ℕ} (s t : Finset (Mode N)) : paired s t ↔
    ∃! c : Choice N, ((entries c).map m0).toFinset = s ∧ ((entries c).map m1).toFinset = t := by
  classical
  constructor
  · intro h
    have hloc (x : Site N) : ∃ z : Option (Fin 2 × Fin 2),
        fiber s x = z.elim ∅ (fun pq => {modeEquiv N (x,pq.1)}) ∧
        fiber t x = z.elim ∅ (fun pq => {modeEquiv N (x,pq.2)}) := by
      obtain ⟨eq,le⟩ := h x
      by_cases hz : (fiber s x).card = 0
      · exact ⟨none, Finset.card_eq_zero.mp hz, Finset.card_eq_zero.mp (eq.symm.trans hz)⟩
      · have ho : (fiber s x).card = 1 := by omega
        obtain ⟨p,hp⟩ := fiber_encode x s ho
        obtain ⟨q,hq⟩ := fiber_encode x t (eq.symm.trans ho)
        exact ⟨some (p,q), hp,hq⟩
    choose c hc using hloc
    have hs (d : Choice N) (ha : ((entries d).map m0).toFinset = s ∧ ((entries d).map m1).toFinset = t) (x : Site N) :
        fiber s x = (d x).elim ∅ (fun pq => {modeEquiv N (x,pq.1)}) ∧ fiber t x = (d x).elim ∅ (fun pq => {modeEquiv N (x,pq.2)}) := by
      constructor
      · rw [← ha.1]; exact pick_fiber d x false
      · rw [← ha.2]; exact pick_fiber d x true
    refine ⟨c, ⟨fs_ext_fiber _ _ fun x => (pick_fiber c x false).trans (hc x).1.symm,
      fs_ext_fiber _ _ fun x => (pick_fiber c x true).trans (hc x).2.symm⟩, ?_⟩
    intro d hd
    funext x
    have H1 := (hs d hd x).1.symm.trans (hc x).1
    have H2 := (hs d hd x).2.symm.trans (hc x).2
    cases hc' : c x <;> cases hd' : d x <;> simp_all
    exact Prod.ext H1 H2
  · rintro ⟨c,⟨hs,ht⟩,_⟩ x
    have h0 := pick_fiber c x false
    have h1 := pick_fiber c x true
    change fiber ((entries c).map m0).toFinset x = _ at h0
    change fiber ((entries c).map m1).toFinset x = _ at h1
    rw [hs] at h0
    rw [ht] at h1
    rw [h0,h1]
    cases c x <;> simp
lemma regroup {I : Type*} [Fintype I] [DecidableEq I] (a b c d : I) (L M P Q : List I)
    (hM : M.length = L.length) (hP : P.length = L.length) :
    W [a,b,c,d] * (W L * (W M * (W P * W Q))) = W (a::L) * (W (b::M) * (W (c::P) * W (d::Q))) := by
  let n := L.length
  have hn : (-1 : ℂ) ^ (n*2) = 1 := by rw [Nat.mul_comm n 2, pow_mul]; norm_num
  have h3 : (-1 : ℂ) ^ (n*3) = (-1 : ℂ)^n := by rw [show n*3=n+n*2 by omega,pow_add,hn,mul_one]
  have hs1 := W_swap [b,c,d] L
  have hs2 := W_swap [c,d] M
  have hs3 := W_swap [d] P
  simp only [W_cons, W_nil, mul_one, List.length_cons, List.length_nil, Nat.zero_add, hM, hP, ← show n = L.length from rfl, h3, hn, one_smul] at hs1 hs2 hs3
  let z := (-1 : ℂ)^n
  calc
    _ = gen a * ((gen b * (gen c * gen d)) * W L) * (W M * (W P * W Q)) := by simp only [W_cons, W_nil, mul_one]; noncomm_ring
    _ = z • ((gen a * W L) * (gen b * ((gen c * gen d) * W M) * (W P * W Q))) := by rw [hs1]; simp only [mul_smul_comm, smul_mul_assoc]; congr 1; noncomm_ring
    _ = z • ((gen a * W L) * ((gen b * W M) * (gen c * (gen d * W P) * W Q))) := by rw [hs2]; congr 1; noncomm_ring
    _ = (z*z) • (W (a::L) * (W (b::M) * (W (c::P) * W (d::Q)))) := by
      rw [hs3]
      simp only [mul_smul_comm, smul_mul_assoc, smul_smul, W_cons]
      congr 1
      noncomm_ring
    _ = _ := by rw [← pow_two, show z^2 = _ from (pow_mul (-1 : ℂ) n 2).symm, hn, one_smul]
lemma split_flat {I E : Type*} [Fintype I] [DecidableEq I] (a b p q : E → I) (xs : List E) :
    W (xs.flatMap fun x => [a x,p x,b x,q x]) = (-1 : ℂ)^xs.length •
      (W (xs.map a) * (W (xs.map b) * (W (xs.map p) * W (xs.map q)))) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h : W [a x,p x,b x,q x] = -W [a x,b x,p x,q x] := by
      simp only [W_cons, W_nil, mul_one]
      rw [← mul_assoc (gen (p x)), gen_swap (p x) (b x), neg_mul, mul_neg]
      simp only [mul_assoc]
    simp only [List.flatMap_cons, W_append, ih, h, mul_smul_comm, neg_mul, List.length_cons,
      pow_succ, mul_smul, neg_one_smul, List.map_cons]
    congr 2
    apply regroup <;> simp
lemma expand_prod {P R : Type*} [Fintype P] [Semiring R] (n : ℕ) (f : Fin n → P → R) :
    (List.ofFn (fun i => ∑ p, f i p)).prod = ∑ c : Fin n → P, (List.ofFn (fun i => f i (c i))).prod := by
  induction n with
  | zero => simp [List.ofFn_zero]
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, ih, sum_cons, Finset.sum_mul]
    simp_rw [Finset.mul_sum, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.prod_cons]
def a0 {N : ℕ} (p : Mode N) := auxIndex (N := N) 0 (insertionIndex p)
def a1 {N : ℕ} (p : Mode N) := auxIndex (N := N) 1 (insertionIndex p)
noncomputable def siteTerm {N : ℕ} (κ : Fin 2 → ℂ) (x : Site N) (o : Option (Fin 2 × Fin 2)) : Grassmann N :=
  o.elim 1 fun pq => (κ pq.1 * κ pq.2) • W [a0 (m0 (x,pq)), physIndex 0 (m0 (x,pq)), a1 (m1 (x,pq)), physIndex 1 (m1 (x,pq))]
lemma local_sum {N : ℕ} (κ : Fin 2 → ℂ) (x : Site N) :
    (∑ o, siteTerm κ x o) = 1 +
      (∑ p : Fin 2, κ p • (gen (a0 (m0 (x,p,p))) * gen (physIndex 0 (m0 (x,p,p))))) *
      (∑ q : Fin 2, κ q • (gen (a1 (m1 (x,q,q))) * gen (physIndex 1 (m1 (x,q,q))))) := by
  classical
  rw [Fintype.sum_option (siteTerm κ x), Fintype.sum_prod_type (fun pq => siteTerm κ x (some pq)), Finset.sum_mul]
  simp only [Finset.mul_sum, siteTerm, Option.elim, W_cons, W_nil, mul_one, mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc, m0, m1]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  rw [mul_comm (κ p) (κ q)]
lemma site_expand {N : ℕ} (κ : Fin 2 → ℂ) (c : Choice N) (xs : List (Site N)) :
    (xs.map (fun x => siteTerm κ x (c x))).prod =
      let es := xs.filterMap (fun x => (c x).map (Prod.mk x))
      (es.map (fun e => κ e.2.1 * κ e.2.2)).prod •
        W (es.flatMap fun e => [a0 (m0 e), physIndex 0 (m0 e), a1 (m1 e), physIndex 1 (m1 e)]) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    cases h : c x <;> simp [h, siteTerm, List.flatMap_cons, smul_smul, mul_assoc, mul_comm]
lemma list_prod_mul {E : Type*} (l : List E) (f g : E → ℂ) :
    (l.map (fun e => f e * g e)).prod = (l.map f).prod * (l.map g).prod := by
  induction l <;> simp_all [mul_left_comm, mul_assoc]
noncomputable def weight {N : ℕ} (κ : Fin 2 → ℂ) (p : List (Mode N)) := (p.map (fun i => κ ((modeEquiv N).symm i).2)).prod
lemma phase_congr {N : ℕ} (κ : Fin 2 → ℂ) (es : List (Entry N)) :
    (es.map (fun e => κ e.2.1 * κ e.2.2)).prod = weight κ (es.map m0) * weight κ (es.map m1) := by
  rw [list_prod_mul]
  simp only [weight, List.map_map, Function.comp_def, m0, m1, Equiv.symm_apply_apply]
noncomputable def grouped {N : ℕ} (C : Matrix (Aux N) (Aux N) ℂ) (K : ℕ) (p q : List (Mode N)) : Grassmann N :=
    (Expo K (quad (auxIndex 0) C) * W ((p.map insertionIndex).map (auxIndex 0))) *
      ((Expo K (quad (auxIndex 1) C) * W ((q.map insertionIndex).map (auxIndex 1))) * (W (p.map (physIndex 0)) * W (q.map (physIndex 1))))
lemma form {N : ℕ} [NeZero N] (lam : ℂ) (κ : Fin 2 → ℂ) :
    integrand N lam κ = Expo (4*(N*N)) (quad (auxIndex 0) (quadraticMatrix N lam) + quad (auxIndex 1) (quadraticMatrix N lam)) *
      (List.ofFn (fun x : Site N => ∑ o, siteTerm κ x o)).prod := by
  unfold integrand
  dsimp only
  have he : (List.ofFn (fun x : Site N => ∑ o, siteTerm κ x o)) =
      (List.finRange (N*N)).map (fun x : Site N => 1 +
      (∑ p : Fin 2, κ p • (gen (a0 (m0 (x,p,p))) * gen (physIndex 0 (m0 (x,p,p))))) *
      (∑ q : Fin 2, κ q • (gen (a1 (m1 (x,q,q))) * gen (physIndex 1 (m1 (x,q,q)))))) := by
    simp only [local_sum, List.ofFn_eq_map]
  rw [he]
  simp only [Expo, fact, quad, W_cons, W_nil, mul_one, Fin.sum_univ_two]
  rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
lemma integrand_expand {N : ℕ} [NeZero N] (lam : ℂ) (κ : Fin 2 → ℂ) :
    integrand N lam κ = ∑ c : Choice N,
      let es := entries c
      let p := es.map m0
      let q := es.map m1
      (weight κ p * weight κ q * (-1:ℂ)^es.length) • grouped (quadraticMatrix N lam) (2*(N*N)) p q := by
  rw [form]
  let C := quadraticMatrix N lam
  let K := 2*(N*N)
  have eK : 4*(N*N) = 2*K := by dsimp [K]; omega
  have hn (l : Fin 2) (k : ℕ) (hk : K < k) : quad (auxIndex l) C ^ k = 0 :=
    quad_nil _ C k (by dsimp [K] at hk; omega)
  rw [eK, exp_split _ _ (quad_comm_quad _ _ C) K (hn 0) (hn 1), expand_prod, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [List.ofFn_eq_map, site_expand]
  change _ * (((entries c).map (fun e => κ e.2.1 * κ e.2.2)).prod • _) = _
  rw [phase_congr, split_flat, mul_smul_comm, mul_smul_comm, smul_smul]
  congr 1
  unfold grouped
  simp only [List.map_map, Function.comp_def]
  let es := entries c
  let g0 := Expo K (quad (auxIndex 0) C)
  let g1 := Expo K (quad (auxIndex 1) C)
  let A := W (es.map fun e => a0 (m0 e))
  let B := W (es.map fun e => a1 (m1 e))
  let P := W (es.map fun e => physIndex 0 (m0 e)) * W (es.map fun e => physIndex 1 (m1 e))
  have H : g1 * A = A * g1 := expo_comm _ _ _ (quad_comm _ C _)
  change g0*g1 * (A*(B*P)) = (g0*A)*((g1*B)*P)
  calc
    _ = g0 * (g1*A) * (B*P) := by noncomm_ring
    _ = _ := by rw [H]; noncomm_ring
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
lemma eval_grouped {N : ℕ} (C : Matrix (Aux N) (Aux N) ℂ) (K : ℕ) (p q : List (Mode N)) (s t : Finset (Mode N)) :
    coeff (supp s t) (grouped C K p q) =
    topExp C K (p.map insertionIndex) * (topExp C K (q.map insertionIndex) * (coeff s (W p) * coeff t (W q))) := by
  unfold grouped topExp
  have H z : Expo K (quad id C) * W z = expandE id C K z := by simpa only [List.map_id] using expo_append id C K z
  rw [expo_append, expo_append, H, H]
  unfold expandE
  simp only [List.map_id, map_sum, map_smul, smul_eq_mul]
  simp only [Finset.sum_mul, Finset.mul_sum, Finset.smul_sum, map_sum, map_smul, smul_mul_assoc,
    mul_smul_comm, smul_eq_mul, block4]
  refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun u _ =>
    Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun v _ => ?_))))
  ring
lemma layer_eq {N : ℕ} [NeZero N] (lam : ℂ) (κ : Fin 2 → ℂ) (s : Finset (Mode N)) :
    layerAmplitude N lam κ s = weight κ (modes s) * topExp (quadraticMatrix N lam) (2*(N*N)) ((modes s).map insertionIndex) := by
  have h : s.card ≤ N*N*2 := (Finset.card_le_univ s).trans_eq (Fintype.card_fin _)
  rw [top_eval (quadraticMatrix N lam) (2*(N*N)) ((modes s).map insertionIndex)
    (by simp only [List.length_map, modes_len]; omega) (by simp only [List.length_map, modes_len]; omega)]
  have he : (N*N*4-s.card)%2 ≠ 0 ↔ s.card%2 ≠ 0 := by omega
  simp only [List.length_map, modes_len, he]
  unfold layerAmplitude
  split_ifs <;> simp only [mul_zero, weight, modes, fact, div_eq_mul_inv] <;> ring
end IntegralCheck

open IntegralCheck
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
theorem OMA.solution : type_of% @OMA.S_mo_182680.main := by
  intro N _ lam κ s t
  classical
  change coeff (supp s t) (integrand N lam κ) = evaluatedAmplitude N lam κ s t
  have H0 (d : Choice N) : coeff s (W ((entries d).map m0)) = if ((entries d).map m0).toFinset = s then 1 else 0 :=
    coeff_sorted _ (pick_sorted d false) s
  have H1 (d : Choice N) : coeff t (W ((entries d).map m1)) = if ((entries d).map m1).toFinset = t then 1 else 0 :=
    coeff_sorted _ (pick_sorted d true) t
  rw [integrand_expand]
  simp only [map_sum, map_smul, smul_eq_mul, eval_grouped, H0, H1]
  by_cases h : paired s t
  · obtain ⟨c, hc, unique⟩ := (paired_choice s t).mp h
    have E : evaluatedAmplitude N lam κ s t = layerAmplitude N lam κ s * layerAmplitude N lam κ t := by exact if_pos h
    rw [E, Finset.sum_eq_single_of_mem c (Finset.mem_univ c)]
    · have hp : ((entries c).map m0).SortedLT := pick_sorted c false
      have hq : ((entries c).map m1).SortedLT := pick_sorted c true
      have ep : (entries c).map m0 = modes s := by rw [← sort_eq hp, ← sort_eq (modes_sorted s), modes_fs, hc.1]
      have eq : (entries c).map m1 = modes t := by rw [← sort_eq hq, ← sort_eq (modes_sorted t), modes_fs, hc.2]
      have len : (entries c).length = s.card := by rw [← modes_len s, ← ep, List.length_map]
      simp only [ep, eq, modes_fs, if_true, mul_one]
      by_cases hm : s.card % 2 = 0
      · rw [layer_eq, layer_eq, len, show (-1:ℂ)^s.card=1 by rw [show s.card=2*(s.card/2) by omega,pow_mul]; norm_num]
        ring
      · rw [show layerAmplitude N lam κ s = 0 from if_pos hm, zero_mul]
        have H : topExp (quadraticMatrix N lam) (2*(N*N)) ((modes s).map insertionIndex) = 0 := by
          have hle : s.card ≤ N*N*2 := (Finset.card_le_univ s).trans_eq (Fintype.card_fin _)
          rw [top_eval (quadraticMatrix N lam) (2*(N*N)) ((modes s).map insertionIndex)
            (by simp only [List.length_map,modes_len]; omega) (by simp only [List.length_map,modes_len]; omega)]
          simp only [List.length_map,modes_len]
          exact if_pos (by omega)
        rw [H]
        ring
    · intro d _ hd
      by_cases h0 : ((entries d).map m0).toFinset = s
      · have h1 : ((entries d).map m1).toFinset ≠ t := fun e => hd (unique d ⟨h0,e⟩)
        simp [h1]
      · simp [h0]
  · rw [show evaluatedAmplitude N lam κ s t = 0 from if_neg h]
    apply Finset.sum_eq_zero
    intro c _
    by_cases h0 : ((entries c).map m0).toFinset = s
    · have h1 : ((entries c).map m1).toFinset ≠ t := by
        intro e
        apply h
        intro x
        rw [← h0, ← e, show fiber ((entries c).map m0).toFinset x = _ from pick_fiber c x false,
          show fiber ((entries c).map m1).toFinset x = _ from pick_fiber c x true]
        cases c x <;> simp
      simp [h1]
    · simp [h0]
