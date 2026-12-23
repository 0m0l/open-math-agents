import OMAReductions.R_oeis_a280074_R2

/-!
# Short CRT progressions for the remaining prime-signature search

Credit: @William7743 with Codex. This refines H3 of @ddanila's R2.
Source: https://github.com/lefttosolve2/open-math-agents/blob/ad2f25a5117d1c18f7f9d754da91485febc286be/reductions/oeis-a280074.R2.lean
Background: https://oeis.org/A280074 and https://oeis.org/A034173

Sort the eight distinct prime bases of order e. Keep only the largest m
and their positions. Their prime powers give one residue for k modulo M.
Even the smallest possible M allows only a few lifts below the witness.

 e    m    lower bound on product of bases    maximum number of lifts
 3    8              9699690                            18
 4    5               323323                             2
 5    4                46189                             1
 6    3                 4199                             3
 7    3                 4199                             1

Each remaining statement is a finite sieve over increasing prime tuples,
their distinct offsets and these lifts. No enumeration is asserted here.
-/

namespace OMA.R_oeis_a280074_R2_H3_R1
open OMA.S_oeis_a280074 Finset

/-- Keep the 8 largest bases for cubes. -/
def H1 : Prop :=
  ∀ (p : Fin 8 → ℕ) (f : Fin 8 → Fin 8),
    StrictMono p → Function.Injective f →
    (∀ i, (p i).Prime ∧ ![2,3,5,7,11,13,17,19] i ≤ p i ∧ 4 * p i ^ 3 ≤ 15629706728408103441375) →
    ∀ co : (List.finRange 8).Pairwise (Function.onFun Nat.Coprime (fun i => p i ^ 3)),
    ∀ l : ℕ, l < 18 →
    let z := (Nat.chineseRemainderOfList (fun i => p i ^ 3 - (f i).val)
      (fun i => p i ^ 3) (List.finRange 8) co).val
    let x := z + (∏ i, p i ^ 3) * l
    1 ≤ x → x < 15629706728408103441368 →
    (∀ i, (x + (f i).val).factorization (p i) = 3) →
    (∀ j : Fin 8, 2 ∈ sig (x + j.val) ∧ 3 ∈ sig (x + j.val)) →
    ∃ j : ℕ, j < 8 ∧ sig (x+j) ≠ sig x

/-- Keep the 5 largest bases for fourth powers. -/
def H2 : Prop :=
  ∀ (p : Fin 5 → ℕ) (f : Fin 5 → Fin 8),
    StrictMono p → Function.Injective f →
    (∀ i, (p i).Prime ∧ ![7,11,13,17,19] i ≤ p i ∧ 4 * p i ^ 4 ≤ 15629706728408103441375) →
    ∀ co : (List.finRange 5).Pairwise (Function.onFun Nat.Coprime (fun i => p i ^ 4)),
    ∀ l : ℕ, l < 2 →
    let z := (Nat.chineseRemainderOfList (fun i => p i ^ 4 - (f i).val)
      (fun i => p i ^ 4) (List.finRange 5) co).val
    let x := z + (∏ i, p i ^ 4) * l
    1 ≤ x → x < 15629706728408103441368 →
    (∀ i, (x + (f i).val).factorization (p i) = 4) →
    (∀ j : Fin 8, 2 ∈ sig (x + j.val) ∧ 4 ∈ sig (x + j.val)) →
    ∃ j : ℕ, j < 8 ∧ sig (x+j) ≠ sig x

/-- Keep the 4 largest bases for fifth powers. -/
def H3 : Prop :=
  ∀ (p : Fin 4 → ℕ) (f : Fin 4 → Fin 8),
    StrictMono p → Function.Injective f →
    (∀ i, (p i).Prime ∧ ![11,13,17,19] i ≤ p i ∧ 4 * p i ^ 5 ≤ 15629706728408103441375) →
    ∀ co : (List.finRange 4).Pairwise (Function.onFun Nat.Coprime (fun i => p i ^ 5)),
    ∀ l : ℕ, l < 1 →
    let z := (Nat.chineseRemainderOfList (fun i => p i ^ 5 - (f i).val)
      (fun i => p i ^ 5) (List.finRange 4) co).val
    let x := z + (∏ i, p i ^ 5) * l
    1 ≤ x → x < 15629706728408103441368 →
    (∀ i, (x + (f i).val).factorization (p i) = 5) →
    (∀ j : Fin 8, 2 ∈ sig (x + j.val) ∧ 5 ∈ sig (x + j.val)) →
    ∃ j : ℕ, j < 8 ∧ sig (x+j) ≠ sig x

/-- Keep the 3 largest bases for sixth and seventh powers. -/
def H4 : Prop :=
  ∀ e : ℕ, 6 ≤ e → e ≤ 7 →
  ∀ (p : Fin 3 → ℕ) (f : Fin 3 → Fin 8),
    StrictMono p → Function.Injective f →
    (∀ i, (p i).Prime ∧ ![13,17,19] i ≤ p i ∧ 4 * p i ^ e ≤ 15629706728408103441375) →
    ∀ co : (List.finRange 3).Pairwise (Function.onFun Nat.Coprime (fun i => p i ^ e)),
    ∀ l : ℕ, l < (if e = 6 then 3 else 1) →
    let z := (Nat.chineseRemainderOfList (fun i => p i ^ e - (f i).val)
      (fun i => p i ^ e) (List.finRange 3) co).val
    let x := z + (∏ i, p i ^ e) * l
    1 ≤ x → x < 15629706728408103441368 →
    (∀ i, (x + (f i).val).factorization (p i) = e) →
    (∀ j : Fin 8, 2 ∈ sig (x + j.val) ∧ e ∈ sig (x + j.val)) →
    ∃ j : ℕ, j < 8 ∧ sig (x+j) ≠ sig x

lemma lower (v : Fin 8 → ℕ) (inc : StrictMono v) (hp : ∀ i, (v i).Prime)
    (i : Fin 8) : ![2,3,5,7,11,13,17,19] i ≤ v i := by
  have count : ∀ j : Fin 8,
      ((range (![2,3,5,7,11,13,17,19] j)).filter Nat.Prime).card = j.val := by decide +kernel
  by_contra! h
  have sub : (Iic i).image v ⊆ (range (![2,3,5,7,11,13,17,19] i)).filter Nat.Prime := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨mem_range.mpr ((inc.monotone (mem_Iic.mp ha)).trans_lt h), hp a⟩
  have bad := card_le_card sub
  rw [card_image_of_injective _ inc.injective, count] at bad
  simp at bad

lemma sorted (p : Fin 8 → ℕ) (hin : Function.Injective p) :
    ∃ u : Fin 8 → Fin 8, StrictMono (fun i => p (u i)) := by
  let S := univ.image p
  have hS : S.card = 8 := by simp [S, card_image_of_injective _ hin]
  have get (i : Fin 8) : ∃ a, p a = S.orderEmbOfFin hS i := by
    obtain ⟨a,_,ha⟩ := mem_image.mp (S.orderEmbOfFin_mem hS i)
    exact ⟨a, ha⟩
  choose u hu using get
  refine ⟨u, ?_⟩
  simp only [hu]
  exact (S.orderEmbOfFin hS).strictMono

lemma recover {m k e : ℕ} (p : Fin m → ℕ) (f : Fin m → Fin 8)
    (co : (List.finRange m).Pairwise (Function.onFun Nat.Coprime (fun i => p i ^ e)))
    (big : ∀ i, 8 ≤ p i ^ e) (div : ∀ i, p i ^ e ∣ k + (f i).val) :
    k % (∏ i, p i ^ e) =
      (Nat.chineseRemainderOfList (fun i => p i ^ e - (f i).val) (fun i => p i ^ e)
        (List.finRange m) co).val := by
  let a := fun i => p i ^ e - (f i).val
  let b := fun i => p i ^ e
  have h (i : Fin m) (_ : i ∈ List.finRange m) : k ≡ a i [MOD b i] := by
    apply Nat.ModEq.add_right_cancel' (f i).val
    have he : a i + (f i).val = b i :=
      Nat.sub_add_cancel ((f i).isLt.le.trans (big i))
    rw [he]
    exact (Nat.modEq_zero_iff_dvd.mpr (div i)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)).symm
  have below := Nat.chineseRemainderOfList_lt_prod a b (List.finRange m) co
    (fun i _ => Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 8) (big i)))
  have same := Nat.chineseRemainderOfList_modEq_unique a b (List.finRange m) co h
  have prod : ((List.finRange m).map b).prod = ∏ i, p i ^ e := by
    simp [List.finRange, List.map_ofFn, List.prod_ofFn, b, Function.comp_def]
  rw [← prod]
  exact Eq.trans same (Nat.mod_eq_of_lt below)

lemma transfer {k e m L : ℕ} (hk : 1 ≤ k) (lt : k < 15629706728408103441368)
    (he : 3 ≤ e) (v : Fin 8 → ℕ) (inc : StrictMono v)
    (u : Fin 8 → Fin 8)
    (props : ∀ i, (v i).Prime ∧ (k+(u i).val).factorization (v i) = e ∧
      4 * v i ^ e ≤ 15629706728408103441375)
    (signs : ∀ j : Fin 8, 2 ∈ sig (k+j.val) ∧ e ∈ sig (k+j.val))
    (base : Fin m → ℕ) (ix : Fin m → Fin 8) (mono : StrictMono ix)
    (floors : ∀ i, base i = ![2,3,5,7,11,13,17,19] (ix i))
    (period : 15629706728408103441368 ≤ L * ∏ i, base i ^ e)
    (hu : Function.Injective u)
    (test : ∀ (p : Fin m → ℕ) (f : Fin m → Fin 8),
    StrictMono p → Function.Injective f →
    (∀ i, (p i).Prime ∧ base i ≤ p i ∧ 4 * p i ^ e ≤ 15629706728408103441375) →
    ∀ co : (List.finRange m).Pairwise (Function.onFun Nat.Coprime (fun i => p i ^ e)),
    ∀ l : ℕ, l < L →
    let z := (Nat.chineseRemainderOfList (fun i => p i ^ e - (f i).val)
      (fun i => p i ^ e) (List.finRange m) co).val
    let x := z + (∏ i, p i ^ e) * l
    1 ≤ x → x < 15629706728408103441368 →
    (∀ i, (x + (f i).val).factorization (p i) = e) →
    (∀ j : Fin 8, 2 ∈ sig (x + j.val) ∧ e ∈ sig (x + j.val)) →
    ∃ j : ℕ, j < 8 ∧ sig (x+j) ≠ sig x) :
    ∃ j : ℕ, j < 8 ∧ sig (k+j) ≠ sig k := by
  let p := fun i => v (ix i)
  let f := fun i => u (ix i)
  have pi : StrictMono p := inc.comp mono
  have hp (i) : (p i).Prime := (props (ix i)).1
  have eq (i) : (k + (f i).val).factorization (p i) = e := (props (ix i)).2.1
  have floor (i) : base i ≤ p i := by
    rw [floors]
    exact lower v inc (fun j => (props j).1) _
  have co : (List.finRange m).Pairwise (Function.onFun Nat.Coprime (fun i => p i ^ e)) := by
    apply (List.nodup_finRange m).pairwise_of_forall_ne
    intro i _ j _ ne
    exact ((Nat.coprime_primes (hp i) (hp j)).mpr (pi.injective.ne ne)).pow e e
  have big (i) : 8 ≤ p i ^ e :=
    (Nat.pow_le_pow_left (hp i).two_le 3).trans
      (Nat.pow_le_pow_right (hp i).pos he)
  have div (i) : p i ^ e ∣ k + (f i).val :=
    ((hp i).pow_dvd_iff_le_factorization (by omega)).mpr (eq i).ge
  let M := ∏ i, p i ^ e
  have pos : 0 < M := Finset.prod_pos fun i _ => pow_pos (hp i).pos _
  have lifts : k / M < L := by
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    exact lt.trans_le (period.trans (Nat.mul_le_mul_left L (Finset.prod_le_prod'
      (fun i _ => Nat.pow_le_pow_left (floor i) e))))
  have check := test p f pi (hu.comp mono.injective)
    (fun i => ⟨hp i, floor i, (props (ix i)).2.2⟩) co _ lifts
  dsimp only at check
  rw [← recover p f co big div, Nat.mod_add_div] at check
  exact check hk lt eq signs

lemma cap {x p e : ℕ} (pos : 0 < x) (he : 3 ≤ e) (hp : p.Prime)
    (eq : x.factorization p = e) (sq : ∃ q : ℕ, q.Prime ∧ x.factorization q = 2) :
    4 * p^e ≤ x := by
  obtain ⟨q,hq,h⟩ := sq
  have ne : q ≠ p := by
    intro r
    rw [r, eq] at h
    omega
  have d1 := (hq.pow_dvd_iff_le_factorization pos.ne').mpr h.ge
  have d2 := (hp.pow_dvd_iff_le_factorization pos.ne').mpr eq.ge
  have dvd := ((Nat.coprime_primes hq hp).mpr ne).pow 2 e
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hq.two_le 2)).trans
    (Nat.le_of_dvd pos (dvd.mul_dvd_of_dvd_of_dvd d1 d2))

lemma entry {x p e : ℕ} (pos : 0 < x) (hp : p.Prime)
    (eq : x.factorization p = e) (he : 0 < e) : e ∈ sig x :=
  Multiset.mem_map.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp,
    by simpa only [pow_one] using
      (hp.pow_dvd_iff_le_factorization (k := 1) pos.ne').mpr (by omega),pos.ne'⟩,eq⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a280074_R2.H3 := by
  intro cubes fourth fifth high k hk lt e he le p inj data
  obtain ⟨u,inc⟩ := sorted p inj
  have hu : Function.Injective u := fun _ _ h => inc.injective (congrArg p h)
  let v := fun i => p (u i)
  have ps (i) : (v i).Prime ∧ (k+(u i).val).factorization (v i) = e ∧
      4 * v i ^ e ≤ 15629706728408103441375 := by
    obtain ⟨hp,eq,sq⟩ := data (u i)
    exact ⟨hp,eq,(cap (by omega) he hp eq sq).trans (by omega)⟩
  have signs (i : Fin 8) : 2 ∈ sig (k+i.val) ∧ e ∈ sig (k+i.val) := by
    obtain ⟨hp,eq,q,hq,h⟩ := data i
    exact ⟨entry (by omega) hq h (by decide),entry (by omega) hp eq (by omega)⟩
  by_cases h3 : e = 3
  · subst e
    exact transfer (L := 18) hk lt he v inc u ps signs ![2,3,5,7,11,13,17,19]
      (fun i : Fin 8 => i) strictMono_id (fun _ => rfl) (by decide +kernel) hu cubes
  by_cases h4 : e = 4
  · subst e
    exact transfer (L := 2) hk lt he v inc u ps signs ![7,11,13,17,19]
      (fun i : Fin 5 => ⟨i.val+3, by omega⟩) (by intro i j h; simp; omega)
      (by intro i; fin_cases i <;> rfl) (by decide +kernel) hu fourth
  by_cases h5 : e = 5
  · subst e
    exact transfer (L := 1) hk lt he v inc u ps signs ![11,13,17,19]
      (fun i : Fin 4 => ⟨i.val+4, by omega⟩) (by intro i j h; simp; omega)
      (by intro i; fin_cases i <;> rfl) (by decide +kernel) hu fifth
  have h6 : 6 ≤ e := by omega
  exact transfer (L := if e = 6 then 3 else 1) hk lt he v inc u ps signs ![13,17,19]
    (fun i : Fin 3 => ⟨i.val+5, by omega⟩) (by intro i j h; simp; omega)
    (by intro i; fin_cases i <;> rfl) (by interval_cases e <;> decide +kernel) hu (high e h6 le)

end OMA.R_oeis_a280074_R2_H3_R1

