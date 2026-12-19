import OMAStatements.S_mo_373167

open Matrix Finset
open OMA.S_mo_373167
open scoped BigOperators
namespace SparseLU

def extend {n : ℕ} (e : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) where
  toFun := Fin.cases 0 (Fin.succ ∘ e)
  invFun := Fin.cases 0 (Fin.succ ∘ e.symm)
  left_inv i := by refine Fin.cases ?_ (fun j => ?_) i <;> simp
  right_inv i := by refine Fin.cases ?_ (fun j => ?_) i <;> simp

lemma perm_apply' {K : Type*} [Field K] {n : ℕ} (p q : Equiv.Perm (Fin n))
    (M : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    (p.permMatrix K * M * q.permMatrix K) i j = M (p i) (q.symm j) := by
  rw [show (p.permMatrix K * M * q.permMatrix K) i j =
      Matrix.vecMul ((p.permMatrix K * M) i) (q.permMatrix K) j from rfl,
    Matrix.vecMul_permMatrix]
  change ((p.permMatrix K).mulVec (fun k => M k (q.symm j))) i = _
  rw [Matrix.permMatrix_mulVec]
  rfl

lemma upper {K : Type*} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    ∃ p q : Equiv.Perm (Fin n), ∃ L U : Matrix (Fin n) (Fin n) K,
      L.IsLowerTriangular ∧ U.IsUpperTriangular ∧ A.submatrix p q = L * U := by
  classical
  induction n with
  | zero =>
    refine ⟨1, 1, 0, 0, ?_, ?_, ?_⟩ <;>
      first | exact fun i => Fin.elim0 i | exact Subsingleton.elim _ _
  | succ n ih =>
    by_cases hA : A = 0
    · subst A
      exact ⟨1, 1, 0, 0, by simp, by simp, by simp⟩
    have h : ∃ i j, A i j ≠ 0 := by
      by_contra! h
      exact hA (by ext i j; exact h i j)
    obtain ⟨i,j,hij⟩ := h
    let p := Equiv.swap 0 i
    let q := Equiv.swap 0 j
    let B := A.submatrix p q
    have hB : B 0 0 ≠ 0 := by simpa [B,p,q] using hij
    let S : Matrix (Fin n) (Fin n) K := fun a b => B a.succ b.succ - B a.succ 0 / B 0 0 * B 0 b.succ
    obtain ⟨r,s,L,U,hL,hU,hS⟩ := ih S
    let C := B.submatrix (extend r) (extend s)
    have e00 : C 0 0 = B 0 0 := rfl
    let l : Matrix (Fin (n+1)) (Fin (n+1)) K :=
      Fin.cases (Fin.cases 1 (fun _ => 0)) (fun a => Fin.cases (C a.succ 0 / C 0 0) (L a))
    let u : Matrix (Fin (n+1)) (Fin (n+1)) K := Fin.cases (C 0) (fun a => Fin.cases 0 (U a))
    refine ⟨(extend r).trans p,(extend s).trans q,l,u,?_ ,?_ ,?_⟩
    · intro a b
      refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b
      · simp
      · simp [l]
      · exact fun h : a.succ < 0 => (Fin.not_lt_zero _ h).elim
      · simpa [l] using fun h : a < b => hL h
    · intro a b
      refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b
      · simp
      · simp
      · simp [u]
      · simpa [u] using fun h : b < a => hU h
    · change C = l * u
      ext a b
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b
      · simp [l,u]
      · simp [l,u]
      · simp [l,u, e00, hB]
      · have hS' : C a.succ b.succ - C a.succ 0 / C 0 0 * C 0 b.succ = (L*U) a b := congrFun (congrFun hS a) b
        simp only [l,u,Fin.cases_succ,Fin.cases_zero, ← Matrix.mul_apply]
        rw [← hS']
        ring

lemma upper' {K : Type*} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    ∃ p q L U, IsPLUQ A p q L U ∧ nnz L + nnz U ≤ 2 * n^2 := by
  classical
  obtain ⟨p,q,L,U,hL,hU,hA⟩ := upper A
  refine ⟨p.symm,q,L,U,⟨hL,hU,?_⟩,?_⟩
  · ext i j
    rw [mul_assoc (Equiv.Perm.permMatrix K p.symm) L U, perm_apply', ← hA]
    simp [Matrix.submatrix_apply]
  · have hb (M : Matrix (Fin n) (Fin n) K) : nnz M ≤ n^2 := by
      unfold nnz
      calc
        _ ≤ (Set.univ : Set (Fin n × Fin n)).ncard := Set.ncard_le_ncard (Set.subset_univ _)
        _ = _ := by simp [pow_two]
    have := hb L
    have := hb U
    omega

abbrev Choices (n : ℕ) := Fin n → Fin 16384 → Fin n

def Mixing {n} (h : ℕ) (E : Fin n → Fin n → Prop) : Prop :=
  ∀ s t : Finset (Fin n), h ≤ s.card → h ≤ t.card → ∃ i ∈ s, ∃ j ∈ t, E i j

lemma avoidance {n : ℕ} (s t : Finset (Fin n))
    (hs : n / 64 + 1 ≤ s.card) (ht : n / 64 + 1 ≤ t.card) :
    ((Finset.univ.filter fun f : Choices n => ∀ i ∈ s, ∀ k, f i k ∉ t).card : ℚ) ≤
      (n : ℚ) ^ (16384*n) / (8 : ℚ)^n := by
  classical
  let P : Finset (Choices n) := univ.filter fun f => ∀ i ∈ s, ∀ k, f i k ∉ t
  let g : P → (s → Fin 16384 → (univ \ t : Finset (Fin n))) ×
      ((univ \ s : Finset (Fin n)) → Fin 16384 → Fin n) :=
    fun f => (fun i k => ⟨f.val i k, Finset.mem_sdiff.mpr ⟨mem_univ _, (mem_filter.mp f.property).2 i i.property k⟩⟩,
      fun i k => f.val i k)
  have hg : Function.Injective g := by
    intro a b h
    apply Subtype.ext
    funext i k
    by_cases hi : i ∈ s
    · exact congrArg (fun x => (x.1 ⟨i,hi⟩ k).val) h
    · exact congrArg (fun x => x.2 ⟨i,mem_sdiff.mpr ⟨mem_univ _,hi⟩⟩ k) h
  have hcard := Fintype.card_le_of_injective g hg
  simp [← pow_mul, Nat.mul_comm] at hcard
  have hct : t.card ≤ n := by simpa using card_le_univ t
  have hpow : ((n-t.card : ℕ) : ℚ) ≤ (n : ℚ)*(63/64) := by
    rw [Nat.cast_sub hct]
    have hnat : n ≤ 64*t.card := by omega
    have hq : (n : ℚ) ≤ 64*(t.card : ℚ) := by exact_mod_cast hnat
    linarith
  have hcs : s.card ≤ n := by simpa using card_le_univ s
  have hm : 3*n ≤ 256*s.card := by omega
  have hbase : (63/64 : ℚ)^64 ≤ 1/2 := by norm_num
  have hb : (63/64 : ℚ)^(16384*s.card) ≤ (1/8 : ℚ)^n := calc
    _ = ((63/64 : ℚ)^64)^(256*s.card) := by rw [← pow_mul]; congr 1; omega
    _ ≤ (1/2 : ℚ)^(256*s.card) := pow_le_pow_left₀ (by norm_num) hbase _
    _ ≤ (1/2 : ℚ)^(3*n) := by
      obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hm
      rw [hk, pow_add]
      calc
        _ ≤ (1/2 : ℚ)^(3*n) * 1 := by gcongr; exact pow_le_one₀ (by norm_num) (by norm_num)
        _ = _ := mul_one _
    _ = _ := by rw [pow_mul]; norm_num
  change (P.card : ℚ) ≤ _
  calc
    _ ≤ ((n-t.card : ℕ) : ℚ)^(16384*s.card) * (n : ℚ)^(16384*(n-s.card)) := by
      have H : P.card ≤ (n-t.card)^(16384*s.card) * n^(16384*(n-s.card)) := by simpa [Nat.mul_comm] using hcard
      exact_mod_cast H
    _ ≤ ((n : ℚ)*(63/64))^(16384*s.card) * (n : ℚ)^(16384*(n-s.card)) := by gcongr
    _ = (n : ℚ)^(16384*n) * (63/64 : ℚ)^(16384*s.card) := by
      rw [mul_pow, mul_right_comm, ← pow_add]
      congr 2
      omega
    _ ≤ (n : ℚ)^(16384*n) * (1/8 : ℚ)^n := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by simp [div_pow, div_eq_mul_inv, inv_pow]

lemma exists_choices {n : ℕ} (hn : 0 < n) : ∃ f : Choices n,
    ∀ s t : Finset (Fin n), n/64+1 ≤ s.card → n/64+1 ≤ t.card →
      ∃ i ∈ s, ∃ j ∈ t, ∃ k, f i k = j := by
  classical
  let st : Finset (Finset (Fin n) × Finset (Fin n)) :=
    univ.filter fun x => n/64+1 ≤ x.1.card ∧ n/64+1 ≤ x.2.card
  let B (x : Finset (Fin n) × Finset (Fin n)) : Finset (Choices n) :=
    univ.filter fun f => ∀ i ∈ x.1, ∀ k, f i k ∉ x.2
  have bsum := Finset.card_biUnion_le (s := st) (t := B)
  have hst : (st.card : ℚ) ≤ (4 : ℚ)^n := by
    have h := card_le_univ st
    simp [Fintype.card_finset, ← mul_pow] at h
    exact_mod_cast h
  have hb : ((st.biUnion B).card : ℚ) < (n : ℚ)^(16384*n) := calc
    _ ≤ ∑ x ∈ st, ((B x).card : ℚ) := by exact_mod_cast bsum
    _ ≤ ∑ _x ∈ st, (n : ℚ)^(16384*n) / (8 : ℚ)^n := by
      apply Finset.sum_le_sum
      intro x hx
      exact avoidance x.1 x.2 ((mem_filter.mp hx).2.1) ((mem_filter.mp hx).2.2)
    _ ≤ (4 : ℚ)^n * ((n : ℚ)^(16384*n) / (8 : ℚ)^n) := by
      simp only [sum_const, nsmul_eq_mul]
      gcongr
    _ < _ := by
      rw [← mul_div_assoc]
      apply (div_lt_iff₀ (by positivity)).mpr
      have hlt : (4 : ℚ)^n < (8 : ℚ)^n := pow_lt_pow_left₀ (by norm_num) (by norm_num) hn.ne'
      simpa only [mul_comm] using mul_lt_mul_of_pos_right hlt (show 0 < (n : ℚ)^(16384*n) by positivity)
  have hbu : (st.biUnion B).card < Fintype.card (Choices n) := by
    have H : (st.biUnion B).card < n^(16384*n) := by exact_mod_cast hb
    simpa [← pow_mul, Nat.mul_comm, Choices] using H
  obtain ⟨f, hf⟩ := Finset.exists_mem_notMem_of_card_lt_card (t := (univ : Finset (Choices n))) (by simpa using hbu)
  refine ⟨f, fun s t hs ht => ?_⟩
  by_contra! h
  apply hf.2
  refine mem_biUnion.mpr ⟨(s,t), mem_filter.mpr ⟨mem_univ _, hs, ht⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
  exact fun i hi k hj => h i hi (f i k) hj k rfl

lemma prune {n : ℕ} (f : Choices n)
    (hf : ∀ s t : Finset (Fin n), n/64+1 ≤ s.card → n/64+1 ≤ t.card →
      ∃ i ∈ s, ∃ j ∈ t, ∃ k, f i k = j) :
    ∃ E : Fin n → Fin n → Prop, (∀ i, E i i) ∧ Mixing (2*(n/64+1)) E ∧
      ∀ (s t : Fin n), (∀ v : Finset (Fin n), (∀ j ∈ v, E s j) → v.card ≤ 1048577) ∧
        (∀ v : Finset (Fin n), (∀ i ∈ v, E i t) → v.card ≤ 1048577) := by
  classical
  let H (j : Fin n) : Finset (Fin n × Fin 16384) := univ.filter fun ik => f ik.1 ik.2 = j
  let Bad : Finset (Fin n) := univ.filter fun j => 1048576 < (H j).card
  have ht : (∑ j, (H j).card) = 16384*n := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := fun ik : Fin n × Fin 16384 => f ik.1 ik.2)
      (s := univ) (t := univ) (fun _ _ => mem_univ _)]
    simp [Nat.mul_comm]
  have hbad : Bad.card ≤ n/64 := by
    have hm : Bad.card * 1048576 ≤ ∑ j ∈ Bad, (H j).card := by
      rw [← show (∑ _j ∈ Bad, (1048576 : ℕ)) = Bad.card * 1048576 by simp]
      exact Finset.sum_le_sum fun j hj => Nat.le_of_lt (Finset.mem_filter.mp hj).2
    have hsum := Finset.sum_le_sum_of_subset (f := fun j => (H j).card) (Finset.subset_univ Bad)
    rw [ht] at hsum
    omega
  let E (i j : Fin n) : Prop := i = j ∨ (j ∉ Bad ∧ ∃ k, f i k = j)
  refine ⟨E, fun i => Or.inl rfl, ?_, ?_⟩
  · intro s t hs hct
    have hc : n/64+1 ≤ (t \ Bad).card := by
      have := Finset.card_sdiff_add_card_inter t Bad
      have := Finset.card_le_card (Finset.inter_subset_right (s₁ := t) (s₂ := Bad))
      omega
    obtain ⟨i,hi,j,hj,k,hk⟩ := hf s (t \ Bad) (by omega) hc
    obtain ⟨hjt,hjb⟩ := Finset.mem_sdiff.mp hj
    exact ⟨i,hi,j,hjt,Or.inr ⟨hjb,k,hk⟩⟩
  · intro s t
    constructor
    · intro v hv
      let S : Finset (Fin n) := univ.image (f s)
      have hsub : v ⊆ insert s S := by
        intro j hj
        rcases hv j hj with rfl | ⟨_, k, rfl⟩
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ k))
      have h₁ := Finset.card_le_card hsub
      have h₂ := Finset.card_insert_le s S
      have h₃ : S.card ≤ 16384 := by simpa [S] using (Finset.card_image_le (s := (univ : Finset (Fin 16384))) (f := f s))
      omega
    · intro v hv
      by_cases hbad' : t ∈ Bad
      · have hsub : v ⊆ {t} := by
          intro i hi
          rcases hv i hi with rfl | ⟨hh,_⟩
          · simp
          · exact False.elim (hh hbad')
        exact (Finset.card_le_card hsub).trans (by simp)
      · let T : Finset (Fin n) := (H t).image Prod.fst
        have hsub : v ⊆ insert t T := by
          intro i hi
          rcases hv i hi with rfl | ⟨_,k,hk⟩
          · exact mem_insert_self _ _
          · exact mem_insert_of_mem (Finset.mem_image.mpr ⟨(i,k), mem_filter.mpr ⟨mem_univ _,hk⟩,rfl⟩)
        have h₁ := Finset.card_le_card hsub
        have h₂ := Finset.card_insert_le t T
        have h₃ : T.card ≤ (H t).card := Finset.card_image_le
        have h₄ : (H t).card ≤ 1048576 := by simpa [Bad] using hbad'
        omega

abbrev R := MvPolynomial (ℕ × ℕ) ℚ
abbrev F := FractionRing R

noncomputable def gpol {α β : Type*} (E : α → β → Prop) (f : α → β → ℕ × ℕ) :
    Matrix α β R := by
  classical
  exact fun i j => if E i j then MvPolynomial.X (f i j) else 0

noncomputable def gen {α β : Type*} (E : α → β → Prop) (f : α → β → ℕ × ℕ) :
    Matrix α β F := (gpol E f).map (algebraMap R F)

lemma generic {α β : Type*} [Fintype α] [Fintype β]
    (E : α → β → Prop) (f : α → β → ℕ × ℕ)
    (hf : Function.Injective (fun ij : α × β => f ij.1 ij.2))
    (c : α → F) (hc : ∀ i, c i ≠ 0) (hne : Nonempty α)
    (hz : c ᵥ* gen E f = 0) (hE : ∀ j, ∃ i, E i j) :
    Fintype.card β < Fintype.card α := by
  classical
  let ι := algebraMap R F
  have hi : Function.Injective ι := IsFractionRing.injective R F
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finset
    (nonZeroDivisors R) (Finset.univ.image c)
  have hb' (i : α) : ∃ a : R, ι a = ι b * c i := by
    obtain ⟨a,ha⟩ := hb (c i) (Finset.mem_image_of_mem c (Finset.mem_univ i))
    exact ⟨a, ha.trans (Algebra.smul_def _ _)⟩
  choose a ha using hb'
  have ha0 (i : α) : ι (a i) ≠ 0 := by
    rw [ha]
    apply mul_ne_zero _ (hc i)
    exact fun he => (mem_nonZeroDivisors_iff_ne_zero.mp b.property) (hi (he.trans (map_zero ι).symm))
  have hpol (j : β) : ∑ i, a i * gpol E f i j = 0 := by
    apply hi
    rw [map_zero, map_sum]
    simp only [map_mul, ha, mul_assoc]
    rw [← Finset.mul_sum]
    have hh := congrFun hz j
    change ∑ i, c i * ι (gpol E f i j) = 0 at hh
    rw [hh, mul_zero]
  let M := (gen E f).vecMulLinear
  have hsingle (j : β) : Pi.single j 1 ∈ LinearMap.range M := by
    obtain ⟨i,hij⟩ := hE j
    let D := MvPolynomial.pderiv (R := ℚ) (f i j)
    have hder (i' : α) (j' : β) : D (gpol E f i' j') = if i' = i ∧ j' = j then 1 else 0 := by
      by_cases h : i' = i ∧ j' = j
      · obtain ⟨rfl,rfl⟩ := h
        simp [D, gpol, hij]
      · have hh : f i' j' ≠ f i j := fun he => h (Prod.mk.inj (hf he))
        by_cases h' : E i' j' <;> simp [D,gpol,h,h',hh]
    have he (j' : β) : (∑ k, D (a k) * gpol E f k j') = -(if j' = j then a i else 0) := by
      have hh := congrArg D (hpol j')
      have hmul (x y : R) : D (x*y) = D x*y + x*D y := MvPolynomial.pderiv_mul
      simp only [map_sum, hmul, map_zero, Finset.sum_add_distrib] at hh
      rw [show (∑ k, a k * D (gpol E f k j')) = if j' = j then a i else 0 by
        by_cases hj : j' = j <;> simp [hder,hj]] at hh
      exact eq_neg_of_add_eq_zero_left hh
    refine ⟨fun k => (-(ι (a i)))⁻¹ * ι (D (a k)), ?_⟩
    ext j'
    change (∑ k, ((-(ι (a i)))⁻¹ * ι (D (a k))) * ι (gpol E f k j')) = _
    simp only [mul_assoc, ← map_mul, ← Finset.mul_sum, ← map_sum, he, map_neg]
    by_cases hj : j' = j <;> simp [hj, ha0]
  have hs : LinearMap.range M = ⊤ := by
    apply top_unique
    intro v _
    rw [show v = ∑ j, v j • Pi.single j (1 : F) by ext k; simp [Pi.single_apply]]
    exact Submodule.sum_mem _ (fun j _ => (LinearMap.range M).smul_mem (v j) (hsingle j))
  obtain ⟨i⟩ := hne
  have hp : 0 < Module.finrank F (LinearMap.ker M) := Module.finrank_pos_iff_exists_ne_zero.mpr
    ⟨⟨c,hz⟩, fun he => hc i (congrArg (fun v : LinearMap.ker M => v.val i) he)⟩
  have ht : Module.finrank F (LinearMap.range M) = Fintype.card β := by rw [hs]; simp
  have hr := LinearMap.finrank_range_add_finrank_ker M
  rw [ht, Module.finrank_fintype_fun_eq_card] at hr
  omega

noncomputable def fs {α K : Type*} [Fintype α] [Zero K] (v : α → K) : Finset α := by
  classical
  exact Finset.univ.filter fun i => v i ≠ 0

@[simp] lemma mem_fs {α K : Type*} [Fintype α] [Zero K] (v : α → K) (i : α) :
    i ∈ fs v ↔ v i ≠ 0 := by classical simp [fs]

lemma ncard_fs {α K : Type*} [Fintype α] [Zero K] (v : α → K) :
    (Function.support v).ncard = (fs v).card := by
  classical
  rw [← Set.ncard_coe_finset]
  congr 1
  ext i
  simp

def Spread {K : Type*} [Field K] {n : ℕ} (h : ℕ) (B : Matrix (Fin n) (Fin n) K) : Prop :=
  ∀ (c : Fin n → K) (J : Finset (Fin n)), h ≤ (fs c).card →
    (∀ j ∈ J, (c ᵥ* B) j = 0) → J.card < (fs c).card + h

lemma spread {n h : ℕ} (hh : 0 < h) (E : Fin n → Fin n → Prop) (f : Fin n → Fin n → ℕ × ℕ)
    (hf : Function.Injective (fun ij : Fin n × Fin n => f ij.1 ij.2)) (he : Mixing h E) :
    Spread h (gen E f) := by
  classical
  intro c J hc hz
  let S := fs c
  let T := J.filter fun j => ∃ i ∈ S, E i j
  have hsub : T ⊆ J := Finset.filter_subset _ _
  have hx : (J \ T).card < h := by
    by_contra! hx
    obtain ⟨i,hi,j,hj,hij⟩ := he S (J \ T) hc hx
    obtain ⟨hj,hj'⟩ := Finset.mem_sdiff.mp hj
    exact hj' (Finset.mem_filter.mpr ⟨hj,i,hi,hij⟩)
  have hne : Nonempty S := by
    have hs : 0 < S.card := hh.trans_le hc
    obtain ⟨i,hi⟩ := Finset.card_pos.mp hs
    exact ⟨⟨i,hi⟩⟩
  have hcard := generic (α := S) (β := T) (fun i j => E i j) (fun i j => f i j)
    (fun x y hxy => by
      have H := Prod.mk.inj (hf hxy)
      exact Prod.ext (Subtype.ext H.1) (Subtype.ext H.2))
    (fun i => c i) (fun i => (mem_fs _ _).1 i.property) hne
    (by
      ext j
      have hzero := hz j (hsub j.property)
      change (∑ i : S, c i * gen E f i j) = 0
      change (∑ i : Fin n, c i * gen E f i j) = 0 at hzero
      rw [Finset.sum_coe_sort S (fun k : Fin n => c k * gen E f k j)]
      refine (Finset.sum_subset (Finset.subset_univ S) ?_).trans hzero
      intro i _ hi
      simp [show c i = 0 by simpa [S] using hi])
    (fun j => by
      obtain ⟨i,hi,he⟩ := (Finset.mem_filter.mp j.property).2
      exact ⟨⟨i,hi⟩,he⟩)
  simp at hcard
  have ht : (J \ T).card + T.card = J.card := Finset.card_sdiff_add_card_eq_card hsub
  change J.card < S.card + h
  omega

lemma gen_apply {n : ℕ} (E : Fin n → Fin n → Prop) (f : Fin n → Fin n → ℕ × ℕ) (i j : Fin n) :
    gen E f i j ≠ 0 ↔ E i j := by
  classical
  change algebraMap R F (gpol E f i j) ≠ 0 ↔ _
  rw [(IsFractionRing.injective R F).ne_iff' (map_zero (algebraMap R F))]
  by_cases h : E i j <;> simp [gpol,h,MvPolynomial.X_ne_zero]

lemma gen_det {n : ℕ} (E : Fin n → Fin n → Prop) (he : ∀ i, E i i) :
    (gen E (fun i j => (i.val,j.val))).det ≠ 0 := by
  classical
  let e : R →+* ℚ := MvPolynomial.eval fun ij => if ij.1 = ij.2 then 1 else 0
  let A := gpol E (fun i j : Fin n => (i.val,j.val))
  have hA : e.mapMatrix A = 1 := by
    ext i j
    change e (gpol E _ i j) = _
    by_cases hij : i = j
    · subst j
      simp [e,gpol,he]
    · have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
      by_cases h : E i j <;> simp [e,gpol,h,hij,hv]
  intro hz
  have hz' : (algebraMap R F) A.det = 0 := by rw [RingHom.map_det]; exact hz
  have hd : A.det = 0 := (IsFractionRing.injective R F) (hz'.trans (map_zero _).symm)
  have H := congrArg e hd
  rw [RingHom.map_det, hA, Matrix.det_one, map_zero] at H
  exact one_ne_zero H

lemma merge {α K : Type*} [DecidableEq α] [Fintype α] [Field K] [Infinite K] (v w : α → K) :
    ∃ t : K, fs (v + t • w) = fs v ∪ fs w := by
  classical
  let s : Finset K := insert 0 (Finset.univ.image fun i => -v i / w i)
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset s
  have htz : t ≠ 0 := fun he => ht (he ▸ Finset.mem_insert_self _ _)
  refine ⟨t, ?_⟩
  ext i
  simp only [mem_fs, Finset.mem_union, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hw : w i = 0
  · simp [hw]
  · have hn : v i + t * w i ≠ 0 := by
      intro he
      have he' : t = -v i / w i := (eq_div_iff hw).2 (by linear_combination he)
      apply ht
      rw [he']
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    simp [hn, hw]

lemma dense {K : Type*} [Field K] [Infinite K] {n h : ℕ} (hh : 0 < h) (hn : 16*h ≤ n)
    (B L U : Matrix (Fin n) (Fin n) K) (hB : Spread h B) (hb : B.det ≠ 0)
    (hL : L.IsLowerTriangular) (hU : U.IsUpperTriangular) (hLU : B = L*U) : h^2 ≤ nnz U := by
  classical
  have hl : L.det ≠ 0 := by
    rw [hLU, Matrix.det_mul] at hb
    exact left_ne_zero_of_mul hb
  let : Invertible L := Matrix.invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr hl)
  let V := L⁻¹
  have hV : V.IsLowerTriangular := Matrix.blockTriangular_inv_of_blockTriangular hL
  have hv : V * L = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hl)
  have hvB : V * B = U := by rw [hLU, ← mul_assoc, hv, one_mul]
  have hvd (i : Fin n) : V i i ≠ 0 := by
    have hd : (V i i) * (L i i) = 1 := by
      have he := congrFun (congrFun hv i) i
      rw [Matrix.mul_apply, Matrix.one_apply_eq] at he
      rw [← he]
      symm
      apply Finset.sum_eq_single i
      · intro j _ hj
        rcases lt_or_gt_of_ne hj with hj | hj
        · rw [hL hj, mul_zero]
        · rw [hV hj, zero_mul]
      · simp
    exact left_ne_zero_of_mul (hd ▸ one_ne_zero)
  let a : Fin n := ⟨4*h, by omega⟩
  let b : Fin n := ⟨6*h, by omega⟩
  let J := Finset.Iio a
  let W := Finset.Ico a b
  have hj : J.card = 4*h := by simp [J,a]
  have hw : W.card = 2*h := by simp [W,a,b]; omega
  let Bad := W.filter fun i => (fs (U i)).card < h
  let Good := W.filter fun i => h ≤ (fs (U i)).card
  have hrow (i : Fin n) : V i ᵥ* B = U i := congrFun hvB i
  have hsmall (i) (hi : i ∈ Bad) : (fs (V i)).card < h := by
    have hi' := (Finset.mem_filter.mp hi).2
    have hib : i < b := (Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1).2
    have hsub : fs (V i) ⊆ Finset.Iio b := by
      intro j hj'
      apply Finset.mem_Iio.mpr
      by_contra! ht
      have hv' : i < j := lt_of_lt_of_le hib ht
      exact (mem_fs _ _).mp hj' (hV hv')
    have hcard := Finset.card_le_card hsub
    simp [b] at hcard
    let Z := (Finset.univ : Finset (Fin n)) \ fs (U i)
    have hz : Z.card + (fs (U i)).card = n := by
      have H := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (fs (U i)))
      simpa only [Finset.card_univ, Fintype.card_fin] using H
    by_contra! H
    have hy := hB (V i) Z H (fun j hj => by
      rw [hrow]
      simpa using (Finset.mem_sdiff.mp hj).2)
    omega
  have hz (i) (hi : i ∈ Bad) : ∀ j ∈ J, (V i ᵥ* B) j = 0 := by
    intro j hj'
    rw [hrow]
    exact hU ((Finset.mem_Iio.mp hj').trans_le (Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1).1)
  have combine (s : Finset (Fin n)) (hs : s ⊆ Bad) :
      ∃ c : Fin n → K, (∀ j ∈ J, (c ᵥ* B) j = 0) ∧
        fs c = s.biUnion (fun i => fs (V i)) ∧ (fs c).card < h := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp, by ext i; simp, by simpa [fs]⟩
    | insert i s his ih =>
      have hi := hs (Finset.mem_insert_self i s)
      obtain ⟨c,hcz,hcs,hcc⟩ := ih (fun x hx => hs (Finset.mem_insert_of_mem hx))
      obtain ⟨t,ht⟩ := merge (V i) c
      refine ⟨V i + t • c, ?_, by rw [ht, hcs, Finset.biUnion_insert], ?_⟩
      · intro j hj'
        simp [Matrix.add_vecMul, Matrix.smul_vecMul, hz i hi j hj', hcz j hj']
      · have hcmax := Finset.card_union_le (fs (V i)) (fs c)
        have hcmin := hsmall i hi
        by_contra! htmin
        have hp := hB (V i + t • c) J htmin (fun j hj' => by
          simp [Matrix.add_vecMul, Matrix.smul_vecMul, hz i hi j hj', hcz j hj'])
        rw [ht] at hp
        omega
  obtain ⟨c,_,hc,hch⟩ := combine Bad (fun _ hi => hi)
  have badle : Bad.card < h := by
    refine lt_of_le_of_lt (Finset.card_le_card ?_) hch
    intro i hi
    rw [hc]
    exact Finset.mem_biUnion.mpr ⟨i,hi,(mem_fs _ _).mpr (hvd i)⟩
  have hgood : h ≤ Good.card := by
    have hpart := Finset.card_filter_add_card_filter_not (s := W) (p := fun i => (fs (U i)).card < h)
    change Bad.card + _ = W.card at hpart
    rw [show W.filter (fun i => ¬ (fs (U i)).card < h) = Good by ext i; simp [Good]] at hpart
    omega
  have hsum : h*h ≤ ∑ i ∈ Good, (fs (U i)).card := calc
    _ ≤ Good.card * h := Nat.mul_le_mul_right h hgood
    _ = ∑ _i ∈ Good, h := by simp
    _ ≤ _ := Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
  have hnnz : nnz U = ∑ i, (fs (U i)).card := by
    rw [nnz, ncard_fs]
    let S := fs (fun ij : Fin n × Fin n => U ij.1 ij.2)
    change S.card = _
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.card_bij (fun ij _ => ij.2)
    · simp [S]; aesop
    · intro x hx y hy he
      exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) he
    · intro j hj'
      exact ⟨(i,j), Finset.mem_filter.mpr ⟨(mem_fs _ _).mpr ((mem_fs _ _).mp hj'), rfl⟩, rfl⟩
  rw [pow_two, hnnz]
  exact hsum.trans (Finset.sum_le_sum_of_subset (Finset.subset_univ _))

set_option maxHeartbeats 1500000 in
lemma lower (n : ℕ) (hn : 64 ≤ n) :
    ∃ A : Matrix (Fin n) (Fin n) F, DegreeLE 1048577 A ∧
      ∀ p q L U, IsPLUQ A p q L U → n^2 ≤ 1024*(nnz L + nnz U) := by
  classical
  obtain ⟨g,hg⟩ := exists_choices (show 0 < n by omega)
  obtain ⟨E,hdiag,hE,hdeg⟩ := prune g hg
  let h := 2*(n/64+1)
  let f (i j : Fin n) := (i.val,j.val)
  let A := gen E f
  refine ⟨A, ⟨?_,?_⟩, ?_⟩
  · intro i
    rw [ncard_fs]
    apply (hdeg i i).1 (fs (A i))
    intro j hj
    exact (gen_apply E f i j).1 ((mem_fs (A i) j).1 hj)
  · intro j
    rw [ncard_fs]
    apply (hdeg j j).2 (fs (fun i => A i j))
    intro i hi
    exact (gen_apply E f i j).1 ((mem_fs (fun i => A i j) i).1 hi)
  · intro p q L U hA
    obtain ⟨hL,hU,hA⟩ := hA
    rw [mul_assoc (p.permMatrix F) L U] at hA
    let E' (i j : Fin n) := E (p.symm i) (q j)
    let f' (i j : Fin n) := ((p.symm i).val, (q j).val)
    let B := gen E' f'
    have hf' : Function.Injective (fun ij : Fin n × Fin n => f' ij.1 ij.2) := by
      intro x y he
      exact Prod.ext (p.symm.injective (Fin.ext (congrArg Prod.fst he)))
        (q.injective (Fin.ext (congrArg Prod.snd he)))
    have hmix : Mixing h E' := by
      intro s t hs ht
      obtain ⟨i,hi,j,hj,hij⟩ := hE (s.image p.symm) (t.image q)
        (by simpa [Finset.card_image_of_injective _ p.symm.injective] using hs)
        (by simpa [Finset.card_image_of_injective _ q.injective] using ht)
      obtain ⟨i',hi',rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨j',hj',rfl⟩ := Finset.mem_image.mp hj
      exact ⟨i',hi',j',hj',hij⟩
    have hlu : B = L*U := by
      ext i j
      have he := congrFun (congrFun hA (p.symm i)) (q j)
      rw [perm_apply', Equiv.apply_symm_apply, Equiv.symm_apply_apply] at he
      exact he
    have hdet : B.det ≠ 0 := by
      intro hb
      have he : A = p.permMatrix F * B * q.permMatrix F := by rw [hlu]; exact hA
      have hd := gen_det E hdiag
      change A.det ≠ 0 at hd
      rw [he, Matrix.det_mul, Matrix.det_mul, hb, mul_zero, zero_mul] at hd
      exact hd rfl
    have hU' := dense (show 0 < h by omega) (show 16*h ≤ n by omega) B L U
      (spread (show 0 < h by omega) E' f' hf' hmix) hdet hL hU hlu
    have hsize : n ≤ 32*h := by omega
    calc
      n^2 ≤ (32*h)^2 := by gcongr
      _ = 1024 * h^2 := by ring
      _ ≤ 1024 * (nnz L + nnz U) := Nat.mul_le_mul_left _ (hU'.trans (Nat.le_add_left _ _))

end SparseLU

theorem OMA.solution : type_of% @OMA.S_mo_373167.main := by
  constructor
  · intro d
    exact ⟨2, by norm_num, fun K _ n _ A _ => SparseLU.upper' A⟩
  · exact ⟨1048577, 1024, 64, SparseLU.F, inferInstance, by norm_num, by norm_num, SparseLU.lower⟩
