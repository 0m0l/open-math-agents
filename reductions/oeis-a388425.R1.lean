import OMAStatements.S_oeis_a388425

/-!
# First occurrences of two families of Cantor grid counts

Jason Yuen asked whether every positive even value occurs (OEIS A388425).
The sharp level bound and reflected ternary words yield exact first occurrences.
The remaining question has an equivalent finite arithmetic form below.
Credit: @jh005479-sudo.  Original catalog formalization: @max-otc.
-/

namespace ParallelA388425

open OMA.S_oeis_a388425

theorem cantor_grid_facts :
    let _grid (n : ℕ) : Finset ℕ := by
      classical
      exact (Finset.range (n+1)).filter fun i => (i:ℝ)/n ∈ cantorSet
    let words : ℕ → Finset ℕ :=
      Nat.rec {0} (fun k s => s ∪ s.image (fun j => 2*3^k+j))
    let witness (m : ℕ) : Prop := ∃ k q s : ℕ, 0 < k ∧ 0 < q ∧ ¬ 3 ∣ q ∧
      q*s+1=3^k ∧ (@Finset.filter ℕ (fun i => i*s ∈ words k) (fun i => Finset.decidableMem (i*s) (words k)) (Finset.range (q+1))).card=2*m
    (∀ n k : ℕ, 0 < n → n < 3^k → A368558 n ≤ 2^k) ∧
    (∀ n : ℕ, 0 < n → A368558 (3*n) = 2*A368558 n) ∧
    (∀ k : ℕ, A368558 (3^k) = 2*2^k ∧ ∀ n, 0 < n → n < 3^k → A368558 n < 2*2^k) ∧
    (∀ k : ℕ, 2 ≤ k → A368558 (3^k+1) = 2^k+2 ∧ ∀ n, 0 < n → n < 3^k+1 → A368558 n ≠ 2^k+2) ∧
    (∀ k q s : ℕ, 0 < k → 0 < q → q*s+1=3^k → A368558 q = (@Finset.filter ℕ (fun i => i*s ∈ words k) (fun i => Finset.decidableMem (i*s) (words k)) (Finset.range (q+1))).card) ∧
    (∀ n : ℕ, 0 < n → Even (A368558 n)) ∧
    ((type_of% @OMA.S_oeis_a388425.main) ↔ ∀ m, Odd m → witness m) := by
  intro grid words witness
  have grid_mem {i n : ℕ} : i ∈ grid n ↔ i ≤ n ∧ (i:ℝ)/n ∈ cantorSet := by
    classical
    simp [grid]

  have grid_card (n : ℕ) : A368558 n = (grid n).card := by
    rw [← Set.ncard_coe_finset, A368558]
    congr 1
    ext
    exact grid_mem.symm

  have bound_words {a k : ℕ} (h : a ∈ words k) : a < 3^k := by
    induction k generalizing a with
    | zero => simpa [words] using h
    | succ k ih =>
      change a ∈ words k ∪ (words k).image (fun j => 2*3^k+j) at h
      rcases Finset.mem_union.mp h with h|h
      · have := ih h
        rw [pow_succ]
        omega
      · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
        have := ih hj
        rw [pow_succ]
        omega

  have words_card (k : ℕ) : (words k).card = 2^k := by
    induction k with
    | zero => simp [words]
    | succ k ih =>
      change (words k ∪ (words k).image (fun j => 2*3^k+j)).card = _
      rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (by intro a b h; dsimp at h; omega), ih, pow_succ]
      · omega
      · rw [Finset.disjoint_left]
        intro a ha hm
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hm
        have := bound_words ha
        omega

  have reflected {x : ℝ} {t : ℕ} (h : x ∈ preCantorSet t) : 1-x ∈ preCantorSet t := by
    induction t generalizing x with
    | zero =>
      change 0 ≤ x ∧ x ≤ 1 at h
      change 0 ≤ 1-x ∧ 1-x ≤ 1
      constructor <;> linarith
    | succ t ih =>
      rcases h with ⟨y,hy,rfl⟩|⟨y,hy,rfl⟩
      · exact Or.inr ⟨1-y,ih hy,by ring⟩
      · exact Or.inl ⟨1-y,ih hy,by ring⟩

  have one_C : (1:ℝ) ∈ cantorSet := by
    apply Set.mem_iInter.mpr
    intro t
    simpa using reflected (zero_mem_preCantorSet t)

  have cylinders (k t : ℕ) (x : ℝ) :
      x ∈ preCantorSet (t+k) ↔ ∃ a ∈ words k, ∃ y ∈ preCantorSet t, (3:ℝ)^k*x = a+y := by
    induction k generalizing x with
    | zero => simp [words]
    | succ k ih =>
      rw [show t+(k+1)=t+k+1 by omega, preCantorSet_succ]
      change _ ↔ ∃ a ∈ words k ∪ (words k).image (fun j => 2*3^k+j), ∃ y ∈ _, _
      constructor
      · rintro (⟨z,hz,rfl⟩|⟨z,hz,rfl⟩)
        · obtain ⟨a,ha,y,hy,he⟩ := (ih z).mp hz
          exact ⟨a,Finset.mem_union_left _ ha,y,hy,by rw [pow_succ]; linarith⟩
        · obtain ⟨a,ha,y,hy,he⟩ := (ih z).mp hz
          exact ⟨2*3^k+a,Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha),y,hy,by push_cast; rw [pow_succ]; linarith⟩
      · rintro ⟨a,ha,y,hy,he⟩
        rcases Finset.mem_union.mp ha with ha|ha
        · exact Or.inl ⟨3*x,(ih _).mpr ⟨a,ha,y,hy,by rw [pow_succ] at he; linarith⟩,by ring⟩
        · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ha
          push_cast at he
          exact Or.inr ⟨3*x-2,(ih _).mpr ⟨j,hj,y,hy,by rw [pow_succ] at he; linarith⟩,by ring⟩

  have cover (k : ℕ) {x : ℝ} (hx : x ∈ cantorSet) :
      ∃ a ∈ words k, (a:ℝ) ≤ 3^k*x ∧ 3^k*x ≤ a+1 := by
    have h := Set.mem_iInter.mp hx k
    obtain ⟨a,ha,y,hy,he⟩ := (cylinders k 0 x).mp (by simpa using h)
    change 0 ≤ y ∧ y ≤ 1 at hy
    exact ⟨a,ha,by linarith,by linarith⟩

  have envelope {n k : ℕ} (hn : 0<n) (hlt : n<3^k) : A368558 n ≤ 2^k := by
    classical
    rw [grid_card, ← words_card]
    have exists_cell : ∀ i ∈ grid n, ∃ a ∈ words k, (a:ℝ) ≤ 3^k*(i/n) ∧ (3:ℝ)^k*(i/n) ≤ a+1 :=
      fun i hi => cover k (grid_mem.mp hi).2
    let cell (i : ℕ) := if hi : i ∈ grid n then (exists_cell i hi).choose else 0
    have spec (i : ℕ) (hi : i ∈ grid n) : cell i ∈ words k ∧
        (cell i:ℝ) ≤ 3^k*(i/n) ∧ (3:ℝ)^k*(i/n) ≤ cell i+1 := by
      simpa [cell,hi] using (exists_cell i hi).choose_spec
    apply Finset.card_le_card_of_injOn cell (fun i hi => (spec i hi).1)
    have less (i j : ℕ) (hij : i<j) (hi : i ∈ grid n) (hj : j ∈ grid n) : cell i ≠ cell j := by
      intro eq
      have h₁ := (spec i hi).2.1
      have h₂ := (spec j hj).2.2
      rw [← eq] at h₂
      have hn' : (0:ℝ)<n := by exact_mod_cast hn
      have hk' : (n:ℝ)<3^k := by exact_mod_cast hlt
      have hj' : (i:ℝ)+1≤j := by exact_mod_cast hij
      have h₃ := mul_le_mul_of_nonneg_left hj' (show 0 ≤ (3:ℝ)^k by positivity)
      have h₄ : (3:ℝ)^k*(j/n)≤3^k*(i/n)+1 := by linarith
      field_simp at h₄
      nlinarith
    intro i hi j hj h
    rcases lt_trichotomy i j with h'|h'|h'
    · exact False.elim (less i j h' hi hj h)
    · exact h'
    · exact False.elim (less j i h' hj hi h.symm)

  have triple_grid {n : ℕ} (hn : 0<n) :
      grid (3*n) = grid n ∪ (grid n).image (fun i => 2*n+i) := by
    classical
    ext i
    rw [grid_mem,Finset.mem_union,Finset.mem_image]
    have hn' : (0:ℝ)<n := by exact_mod_cast hn
    constructor
    · rintro ⟨_,hx⟩
      rw [cantorSet_eq_union_halves] at hx
      push_cast at hx
      rcases hx with ⟨y,hy,he⟩|⟨y,hy,he⟩
      · have e : (i:ℝ)/n=y := by field_simp at he ⊢; linarith
        have hy' := (cantorSet_subset_unitInterval hy).2
        have hi : (i:ℝ)≤n := (div_le_one hn').mp (by simpa [e] using hy')
        exact Or.inl (grid_mem.mpr ⟨by exact_mod_cast hi,e ▸ hy⟩)
      · have e : (i:ℝ)=2*n+n*y := by field_simp at he; linarith
        have hy' := cantorSet_subset_unitInterval hy
        have h₁r : (2:ℝ)*n ≤ i := by nlinarith [mul_nonneg hn'.le hy'.1]
        have h₁ : 2*n≤ i := by exact_mod_cast h₁r
        have h₂r : (i:ℝ)≤3*n := by nlinarith [mul_le_mul_of_nonneg_left hy'.2 hn'.le]
        have h₂ : i≤3*n := by exact_mod_cast h₂r
        have e' : ((i-2*n:ℕ):ℝ)/n=y := by rw [Nat.cast_sub h₁]; push_cast; field_simp; linarith
        exact Or.inr ⟨i-2*n,grid_mem.mpr ⟨by omega,e' ▸ hy⟩,by omega⟩
    · rintro (hi|⟨j,hj,rfl⟩)
      · obtain ⟨b,h⟩ := grid_mem.mp hi
        refine ⟨by omega,?_⟩
        rw [cantorSet_eq_union_halves]
        exact Or.inl ⟨_,h,by push_cast; ring⟩
      · obtain ⟨b,h⟩ := grid_mem.mp hj
        refine ⟨by omega,?_⟩
        rw [cantorSet_eq_union_halves]
        exact Or.inr ⟨_,h,by push_cast; field_simp⟩

  have triple_count {n : ℕ} (hn : 0<n) : A368558 (3*n)=2*A368558 n := by
    rw [grid_card,grid_card,triple_grid hn,Finset.card_union_of_disjoint,Finset.card_image_of_injective _ (by intro a b h; dsimp at h; omega)]
    · omega
    · rw [Finset.disjoint_left]
      intro i hi hm
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hm
      have h := (grid_mem.mp hi).1
      omega

  have powers_count (k : ℕ) : A368558 (3^k)=2*2^k := by
    induction k with
    | zero =>
      have e : grid 1 = {0,1} := by
        ext i
        rw [grid_mem]
        simp only [Nat.cast_one, div_one, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hi; omega
        · rintro (rfl|rfl)
          · simpa using zero_mem_cantorSet
          · simpa using one_C
      simp [grid_card,e]
    | succ k ih =>
      rw [pow_succ',triple_count (by positivity),ih,pow_succ]
      omega

  have power_first (k : ℕ) {n : ℕ} (hn : 0<n) (hlt : n<3^k) : A368558 n < 2*2^k := by
    have h := envelope hn hlt
    have hp : 0<2^k := by positivity
    omega

  have anti_mem {k a : ℕ} (hk : 0<k) (ha : a ∈ words k) :
      ((a:ℝ)+1)/(3^k+1) ∈ cantorSet := by
    let x : ℝ := ((a:ℝ)+1)/(3^k+1)
    have powpos : 0<(3:ℝ)^k := by positivity
    have hbound : (a:ℝ)<3^k := by exact_mod_cast bound_words ha
    have hx : 0≤x ∧ x≤1 := by
      dsimp [x]
      constructor
      · positivity
      · apply (div_le_one (by positivity)).mpr; linarith
    have eq : (3:ℝ)^k*x=(a:ℝ)+(1-x) := by dsimp [x]; field_simp; ring
    have stage (t : ℕ) : x ∈ preCantorSet (t*k) := by
      induction t with
      | zero => simpa only [zero_mul, preCantorSet_zero, Set.mem_Icc] using hx
      | succ t ih =>
        rw [Nat.succ_mul]
        exact (cylinders k _ x).mpr ⟨a,ha,1-x,reflected ih,eq⟩
    apply Set.mem_iInter.mpr
    intro t
    exact preCantorSet_antitone (Nat.le_mul_of_pos_right _ hk) (stage t)

  have anti_grid {k : ℕ} (hk : 0<k) :
      grid (3^k+1) = {0,3^k+1} ∪ (words k).image (fun a => a+1) := by
    classical
    ext i
    rw [grid_mem,Finset.mem_union,Finset.mem_image]
    simp only [Finset.mem_insert,Finset.mem_singleton]
    have hpow : 0 < (3:ℝ)^k := by positivity
    have hpowN : 0 < (3:ℕ)^k := by positivity
    constructor
    · rintro ⟨hi,hc⟩
      by_cases h0 : i=0
      · exact Or.inl (Or.inl h0)
      by_cases h1 : i=3^k+1
      · exact Or.inl (Or.inr h1)
      have hr : (i:ℝ) < 3^k+1 := by exact_mod_cast (show i<3^k+1 by omega)
      have hip : 0<(i:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
      obtain ⟨a,ha,lo,hi'⟩ := cover k hc
      push_cast at lo hi'
      have frac : (0:ℝ)< i/(3^k+1) := by positivity
      have frac' : (i:ℝ)/(3^k+1)<1 := (div_lt_one (by positivity)).mpr hr
      have eq : (3:ℝ)^k*(i/(3^k+1))=i-i/(3^k+1) := by field_simp; ring
      rw [eq] at lo hi'
      have low : (a:ℝ)< i := by linarith
      have upper : (i:ℝ)<(a:ℝ)+2 := by linarith
      have l : a< i := by exact_mod_cast low
      have u : i<a+2 := by exact_mod_cast upper
      exact Or.inr ⟨a,ha,by omega⟩
    · rintro ((rfl|rfl)|⟨a,ha,rfl⟩)
      · exact ⟨by omega,by simpa using zero_mem_cantorSet⟩
      · exact ⟨by omega,by rw [div_self (by positivity)]; exact one_C⟩
      · exact ⟨by have := bound_words ha; omega,by push_cast; exact anti_mem hk ha⟩

  have anti_count {k : ℕ} (hk : 0<k) : A368558 (3^k+1)=2^k+2 := by
    rw [grid_card,anti_grid hk,Finset.card_union_of_disjoint,Finset.card_image_of_injective _ (by intro a b h; dsimp at h; omega),words_card]
    · have h : (0:ℕ) ≠ 3^k+1 := Nat.zero_ne_add_one _
      rw [Finset.card_pair h]
      omega
    · rw [Finset.disjoint_left]
      intro i hi hm
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hm
      have h := bound_words ha
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      omega

  have anti_first {k n : ℕ} (hk : 2≤k) (hn : 0<n) (hlt : n<3^k+1) :
      A368558 n ≠ 2^k+2 := by
    by_cases he : n=3^k
    · rw [he,powers_count]
      have h : 2^2 ≤ (2:ℕ)^k := Nat.pow_le_pow_right (by decide) hk
      omega
    · have h := envelope hn (show n<3^k by omega)
      omega

  have endpoint_words (k : ℕ) : 0 ∈ words k ∧ 3^k-1 ∈ words k := by
    induction k with
    | zero => simp [words]
    | succ k ih =>
      change _ ∈ words k ∪ (words k).image _ ∧ _ ∈ words k ∪ (words k).image _
      refine ⟨Finset.mem_union_left _ ih.1,Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,ih.2,?_⟩)⟩
      rw [pow_succ]
      have h : 0 < (3:ℕ)^k := by positivity
      omega

  have period_grid {q s k : ℕ} (hq : 0 < q) (hk : 0 < k) (he : q*s+1=3^k) :
      grid q = (Finset.range (q+1)).filter fun i => i*s ∈ words k := by
    ext i
    rw [grid_mem,Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff]
    apply and_congr_right
    intro hi
    have hqr : (0:ℝ) < q := by exact_mod_cast hq
    have her : (q:ℝ)*s+1=3^k := by exact_mod_cast he
    have hx : 0 ≤ (i:ℝ)/q ∧ (i:ℝ)/q ≤ 1 :=
      ⟨by positivity,(div_le_one hqr).mpr (by exact_mod_cast hi)⟩
    have eq : (3:ℝ)^k*(i/q) = (i:ℝ)*s + i/q := by rw [← her]; field_simp
    constructor
    · intro h
      by_cases h0 : i=0
      · simpa [h0] using (endpoint_words k).1
      by_cases h1 : i=q
      · have eq' : i*s=3^k-1 := by rw [h1]; omega
        rw [eq']; exact (endpoint_words k).2
      have pos : 0 < (i:ℝ)/q := div_pos (by exact_mod_cast Nat.pos_of_ne_zero h0) hqr
      have lt : (i:ℝ)/q < 1 := (div_lt_one hqr).mpr (by exact_mod_cast (show i<q by omega))
      obtain ⟨a,ha,lo,hi'⟩ := cover k h
      rw [eq] at lo hi'
      have l : (a:ℝ)<(i*s:ℕ)+1 := by push_cast; linarith
      have u : ((i*s:ℕ):ℝ)<(a:ℝ)+1 := by push_cast; linarith
      have l' : a < i*s+1 := by exact_mod_cast l
      have u' : i*s < a+1 := by exact_mod_cast u
      rwa [show i*s=a by omega]
    · intro h
      have stage (t : ℕ) : (i:ℝ)/q ∈ preCantorSet (t*k) := by
        induction t with
        | zero => simpa only [zero_mul,preCantorSet_zero,Set.mem_Icc] using hx
        | succ t ih =>
          rw [Nat.succ_mul]
          exact (cylinders k _ _).mpr ⟨_,h,_,ih,by simpa using eq⟩
      apply Set.mem_iInter.mpr
      intro t
      exact preCantorSet_antitone (Nat.le_mul_of_pos_right _ hk) (stage t)

  have even_count {n : ℕ} (hn : 0 < n) : Even (A368558 n) := by
    classical
    let small := (grid n).filter (fun i => 2*i<n)
    have hnr : (0:ℝ) < n := by exact_mod_cast hn
    have refl_grid (i : ℕ) (hi : i ∈ grid n) : n-i ∈ grid n := by
      obtain ⟨h,hx⟩ := grid_mem.mp hi
      apply grid_mem.mpr
      refine ⟨by omega,?_⟩
      have e : ((n-i:ℕ):ℝ)/n = 1-i/n := by rw [Nat.cast_sub h]; field_simp
      rw [e]
      apply Set.mem_iInter.mpr
      intro t
      exact reflected (Set.mem_iInter.mp hx t)
    have ne_mid (i : ℕ) (hi : i ∈ grid n) : 2*i ≠ n := by
      intro h
      have e : (2:ℝ)*i=n := by exact_mod_cast h
      obtain ⟨_,hx⟩ := grid_mem.mp hi
      rw [cantorSet_eq_union_halves] at hx
      rcases hx with ⟨z,hz,he⟩|⟨z,hz,he⟩ <;>
        have bounds := cantorSet_subset_unitInterval hz <;> field_simp at he <;>
        nlinarith [mul_nonneg bounds.1 hnr.le,mul_le_mul_of_nonneg_right bounds.2 hnr.le]
    have partition : grid n = small ∪ small.image (fun j => n-j) := by
      ext i; rw [Finset.mem_union,Finset.mem_image]
      constructor
      · intro hi
        by_cases h : 2*i<n
        · exact Or.inl (Finset.mem_filter.mpr ⟨hi,h⟩)
        · have hm := ne_mid i hi
          have hb := (grid_mem.mp hi).1
          exact Or.inr ⟨n-i,Finset.mem_filter.mpr ⟨refl_grid i hi,by omega⟩,by omega⟩
      · rintro (hi|⟨j,hj,rfl⟩)
        · exact (Finset.mem_filter.mp hi).1
        · exact refl_grid _ (Finset.mem_filter.mp hj).1
    have dis : Disjoint small (small.image (fun i => n-i)) := by
      rw [Finset.disjoint_left]
      rintro i hi h
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
      have h₁ := (Finset.mem_filter.mp hi).2
      have h₂ := (Finset.mem_filter.mp hj).2
      omega
    have cards : (small.image (fun i => n-i)).card = small.card := by
      apply Finset.card_image_iff.mpr
      intro i hi j hj h
      have h₁ := (grid_mem.mp (Finset.mem_filter.mp hi).1).1
      have h₂ := (grid_mem.mp (Finset.mem_filter.mp hj).1).1
      dsimp at h
      omega
    rw [grid_card,partition,Finset.card_union_of_disjoint dis,cards]
    exact ⟨_,rfl⟩

  have primitive_period {q : ℕ} (hq : 0 < q) (h3 : ¬ 3 ∣ q) :
      ∃ k s : ℕ, 0 < k ∧ q*s+1=3^k := by
    have co : Nat.Coprime 3 q := (Nat.prime_three.coprime_iff_not_dvd).mpr h3
    have hk := Nat.totient_pos.mpr hq
    have congr := Nat.ModEq.pow_totient co
    have hle : 1 ≤ (3:ℕ)^q.totient := Nat.one_le_pow _ _ (by decide)
    obtain ⟨s,hs⟩ := (Nat.modEq_iff_dvd' hle).mp congr.symm
    exact ⟨q.totient,s,hk,by omega⟩

  have necessity (h : type_of% @OMA.S_oeis_a388425.main) {m : ℕ} (hm : Odd m) :
      witness m := by
    obtain ⟨z,hz⟩ := hm
    obtain ⟨q,hq,he⟩ := h m (by omega)
    have primitive : ¬ 3 ∣ q := by
      rintro ⟨d,rfl⟩
      have hp : 0 < d := by omega
      rw [triple_count hp] at he
      obtain ⟨y,hy⟩ := even_count hp
      omega
    obtain ⟨k,s,hk,hs⟩ := primitive_period hq primitive
    refine ⟨k,q,s,hk,hq,primitive,hs,?_⟩
    simpa only [grid_card,period_grid hq hk hs] using he

  have sufficiency (odd_witness : ∀ m, Odd m → witness m) :
      type_of% @OMA.S_oeis_a388425.main := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm
      rcases Nat.even_or_odd m with ⟨d,hd⟩|ho
      · obtain ⟨n,hn,he⟩ := ih d (by omega) (by omega)
        exact ⟨3*n,by omega,by rw [triple_count (by omega),he]; omega⟩
      · obtain ⟨k,q,s,hk,hq,_,hs,he⟩ := odd_witness m ho
        exact ⟨q,hq,by rw [grid_card,period_grid (by omega) hk hs]; exact he⟩
  exact ⟨fun _ _ hn hk => envelope hn hk, fun _ hn => triple_count hn, fun k => ⟨powers_count k,fun _ hn h => power_first k hn h⟩, fun k hk => ⟨anti_count (by omega),fun _ hn h => anti_first hk hn h⟩, fun k q s hk hq he => by rw [grid_card,period_grid hq hk he], fun _ hn => even_count hn, ⟨fun h _ hm => necessity h hm,sufficiency⟩⟩

theorem cantor_envelope :
    ∀ n k : ℕ, 0 < n → n < 3^k → A368558 n ≤ 2^k :=
  cantor_grid_facts.1

theorem denominator_tripling :
    ∀ n : ℕ, 0 < n → A368558 (3*n) = 2*A368558 n :=
  cantor_grid_facts.2.1

theorem least_dyadic_count :
    ∀ k : ℕ, A368558 (3^k) = 2*2^k ∧ ∀ n, 0 < n → n < 3^k → A368558 n < 2*2^k :=
  cantor_grid_facts.2.2.1

theorem least_shifted_count :
    ∀ k : ℕ, 2 ≤ k → A368558 (3^k+1) = 2^k+2 ∧ ∀ n, 0 < n → n < 3^k+1 → A368558 n ≠ 2^k+2 :=
  cantor_grid_facts.2.2.2.1

theorem periodic_digit_count :
    let words : ℕ → Finset ℕ := Nat.rec {0} (fun k s => s ∪ s.image (fun j => 2*3^k+j))
    ∀ k q s : ℕ, 0 < k → 0 < q → q*s+1=3^k → A368558 q = (@Finset.filter ℕ (fun i => i*s ∈ words k) (fun i => Finset.decidableMem (i*s) (words k)) (Finset.range (q+1))).card :=
  cantor_grid_facts.2.2.2.2.1

theorem even_grid_count :
    ∀ n : ℕ, 0 < n → Even (A368558 n) :=
  cantor_grid_facts.2.2.2.2.2.1

theorem odd_certificate_criterion :
    let words : ℕ → Finset ℕ := Nat.rec {0} (fun k s => s ∪ s.image (fun j => 2*3^k+j))
    (type_of% @OMA.S_oeis_a388425.main) ↔ ∀ m, Odd m → ∃ k q s : ℕ, 0 < k ∧ 0 < q ∧ ¬ 3 ∣ q ∧ q*s+1=3^k ∧ (@Finset.filter ℕ (fun i => i*s ∈ words k) (fun i => Finset.decidableMem (i*s) (words k)) (Finset.range (q+1))).card=2*m :=
  cantor_grid_facts.2.2.2.2.2.2

end ParallelA388425

namespace OMA.R_oeis_a388425_R1

open OMA.S_oeis_a388425 ParallelA388425

/-- Arithmetic certificates for odd half-counts congruent to 1 modulo four. -/
def H1 : Prop :=
  let words : ℕ → Finset ℕ := Nat.rec {0} (fun k s => s ∪ s.image (fun j => 2*3^k+j))
    ∀ t : ℕ, ∃ k q s : ℕ, 0 < k ∧ 0 < q ∧ ¬ 3 ∣ q ∧ q*s+1=3^k ∧ (@Finset.filter ℕ (fun i => i*s ∈ words k) (fun i => Finset.decidableMem (i*s) (words k)) (Finset.range (q+1))).card=2*(4*t+1)

/-- Arithmetic certificates for odd half-counts congruent to 3 modulo four. -/
def H2 : Prop :=
  let words : ℕ → Finset ℕ := Nat.rec {0} (fun k s => s ∪ s.image (fun j => 2*3^k+j))
    ∀ t : ℕ, ∃ k q s : ℕ, 0 < k ∧ 0 < q ∧ ¬ 3 ∣ q ∧ q*s+1=3^k ∧ (@Finset.filter ℕ (fun i => i*s ∈ words k) (fun i => Finset.decidableMem (i*s) (words k)) (Finset.range (q+1))).card=2*(4*t+3)

theorem necessary (h : type_of% @OMA.S_oeis_a388425.main) : H1 ∧ H2 := by
  constructor
  · intro t
    exact odd_certificate_criterion.mp h _ ⟨2*t,by omega⟩
  · intro t
    exact odd_certificate_criterion.mp h _ ⟨2*t+1,by omega⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a388425.main := by
  intro h₁ h₂
  apply odd_certificate_criterion.mpr
  intro m hm
  obtain ⟨u,hu⟩ := hm
  have cases : m = 4*(m/4)+1 ∨ m = 4*(m/4)+3 := by omega
  rcases cases with c|c
  · simpa only [← c] using h₁ (m/4)
  · simpa only [← c] using h₂ (m/4)

end OMA.R_oeis_a388425_R1
