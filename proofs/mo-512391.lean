import OMAStatements.S_mo_512391

/-!
# Disproof of MathOverflow 512391: Undecidability of WS1S with Büchi's `V₂`

We prove `¬ (type_of% @OMA.S_mo_512391.main)`, showing that no computable algorithm decides
validity of closed formulas in `WS1S + V₂` (Weak Monadic Second-Order Logic of One Successor
augmented with the largest dividing power of two `V₂`).

## Proof Architecture
1. **Fixed Finite Universal `TM0`**: Following Mathlib's `ToPartrec.Code.exists_code`,
   `PartrecToTM2`, `TM2to1`, `TM1to0`, and finite state-support restriction, we obtain a fixed
   finite `TM0.Machine UnivΓ Λ` whose halting problem on `encTM n` matches `(univPartial n).Dom`,
   which is not `ComputablePred` by `ComputablePred.halting_problem`.
2. **Binary-Bit-Chain Grid Shift `SameOffset` in `WS1S + V₂`**:
   - Order `≤` is definable in `WS1S` via downward-closed finite sets (`Finset ℕ`).
   - Powers of two (`0 < p ∧ V₂ p = p`), multiples of `p = 2^k` (`m = 0 ∨ p ≤ V₂ m`), and next
     multiples (`m' = m + p`) are definable.
   - A finite chain `A` from `m` to `n` whose consecutive pairs `x < y` have strictly decreasing
     `V₂ y < p` and no intervening `z` with `V₂ z ≥ V₂ y` forces `y = x + V₂ y` and
     `n - m = ∑_{q ∈ (A.erase m).image V₂} q`. Matching the bit-sets of chains `A` (from `m` to
     `n`) and `A'` (from `m'` to `n'`) defines `n - m = n' - m'` (hence vertical grid shift
     `n' = n + p` between adjacent rows `m` and `m' = m + p`).
3. **`TM0` Space-Time Grid Encoding**:
   For any finite `TM0` machine `M` and input word `l`, we construct a closed `WS1S + V₂` formula
   `haltingFormula M l : Formula 0 0` asserting the existence of a valid halting `p × (T + 1)`
   space-time grid (`p = 2^k`). We prove `haltingFormula M l` holds iff `(TM0.eval M l).Dom`.
4. **Computable Code Reduction & Contradiction**:
   Only row `0`'s initial input cells depend on `l = encTM n`, so `n ↦ (haltingFormula M _).code`
   is primitive recursive (hence `Computable`). A computable decision procedure for `WS1S + V₂`
   would therefore decide `(univPartial n).Dom`, contradicting `ComputablePred.halting_problem`.
-/

namespace OMA.S_mo_512391_Disproof

open Turing OMA.S_mo_512391

/-! ### Section 1: Fixed Finite Universal `TM0` Machine -/

private instance instFintypeK' : Fintype PartrecToTM2.K' :=
  Fintype.ofEquiv (Fin 4)
    { toFun := fun i => match i.1 with
        | 0 => .main
        | 1 => .rev
        | 2 => .aux
        | _ => .stack
      invFun := fun k => match k with
        | .main => ⟨0, by omega⟩
        | .rev => ⟨1, by omega⟩
        | .aux => ⟨2, by omega⟩
        | .stack => ⟨3, by omega⟩
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun k => by cases k <;> rfl }

private def natBits : ℕ → List Bool
  | 0 => []
  | n + 1 => Nat.bodd (n + 1) :: natBits (Nat.div2 (n + 1))
termination_by n => n
decreasing_by
  simp only [Nat.div2_val]
  omega

private lemma natBits_zero : natBits 0 = [] := by
  rw [natBits]

private lemma natBits_pos {n : ℕ} (hn : 0 < n) :
    natBits n = Nat.bodd n :: natBits (Nat.div2 n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 hn)
  rw [natBits]

private lemma primrec_natBits : Primrec natBits := by
  have h2 : Primrec₂ (fun (_ : Unit) (n : ℕ) => natBits n) := by
    refine Primrec.nat_strong_rec (fun (_ : Unit) (n : ℕ) => natBits n)
      (g := fun (_ : Unit) (L : List (List Bool)) =>
        match L.length with
        | 0 => some []
        | k + 1 => (L[Nat.div2 (k + 1)]?).map (fun bs => Nat.bodd (k + 1) :: bs)) ?_ ?_
    · have hlen : Primrec (fun p : Unit × List (List Bool) => p.2.length) :=
        Primrec.list_length.comp Primrec.snd
      have hstep : Primrec (fun p : Unit × List (List Bool) =>
          (p.2[Nat.div2 p.2.length]?).map (fun bs => Nat.bodd p.2.length :: bs)) :=
        Primrec.option_map
          (Primrec.list_getElem?.comp Primrec.snd (Primrec.nat_div2.comp hlen))
          (Primrec.list_cons.comp (Primrec.nat_bodd.comp (hlen.comp Primrec.fst)) Primrec.snd)
      have hcond := Primrec.ite
        (Primrec.eq.comp hlen (Primrec.const 0))
        (Primrec.const (some ([] : List Bool)))
        hstep
      refine hcond.of_eq fun p => ?_
      cases h : p.2.length with
      | zero => simp [h]
      | succ k => simp [h]
    · intro _ n
      cases n with
      | zero => simp [natBits_zero]
      | succ k =>
        have hlt : Nat.div2 (k + 1) < k + 1 := by
          simp only [Nat.div2_val]
          omega
        simp only [List.length_map, List.length_range]
        rw [List.getElem?_map, List.getElem?_range hlt]
        simp [natBits_pos (Nat.succ_pos k)]
  exact h2.comp (Primrec.const ()) Primrec.id

private lemma trPosNum_eq_natBits (p : PosNum) :
    PartrecToTM2.trPosNum p =
      (natBits (p : ℕ)).map (fun b => if b then PartrecToTM2.Γ'.bit1 else PartrecToTM2.Γ'.bit0) := by
  induction p with
  | one =>
    have h1 : ((PosNum.one : PosNum) : ℕ) = 1 := rfl
    rw [h1, natBits_pos (by omega)]
    simp [PartrecToTM2.trPosNum, Nat.bodd, Nat.div2, natBits_zero]
  | bit0 q ih =>
    have hq : 0 < (q : ℕ) := PosNum.cast_pos q
    have hval : ((PosNum.bit0 q : PosNum) : ℕ) = 2 * (q : ℕ) := by
      rw [PosNum.cast_bit0]
      omega
    rw [hval, natBits_pos (by omega)]
    have hbodd : Nat.bodd (2 * (q : ℕ)) = false := by simp [Nat.bodd_mul]
    have hdiv : Nat.div2 (2 * (q : ℕ)) = (q : ℕ) := by simp [Nat.div2_val]
    rw [hbodd, hdiv]
    simp [PartrecToTM2.trPosNum, ih]
  | bit1 q ih =>
    have hq : 0 < (q : ℕ) := PosNum.cast_pos q
    have hval : ((PosNum.bit1 q : PosNum) : ℕ) = 2 * (q : ℕ) + 1 := by
      rw [PosNum.cast_bit1]
      omega
    rw [hval, natBits_pos (by omega)]
    have hbodd : Nat.bodd (2 * (q : ℕ) + 1) = true := by simp [Nat.bodd_succ, Nat.bodd_mul]
    have hdiv : Nat.div2 (2 * (q : ℕ) + 1) = (q : ℕ) := by
      simp only [Nat.div2_val]
      omega
    rw [hbodd, hdiv]
    simp [PartrecToTM2.trPosNum, ih]

private lemma trNat_eq_natBits (n : ℕ) :
    PartrecToTM2.trNat n =
      (natBits n).map (fun b => if b then PartrecToTM2.Γ'.bit1 else PartrecToTM2.Γ'.bit0) := by
  unfold PartrecToTM2.trNat
  have hcast : ((n : Num) : ℕ) = n := by simp
  cases hm : (n : Num) with
  | zero =>
    rw [hm] at hcast
    have hn : n = 0 := hcast.symm
    subst hn
    simp [PartrecToTM2.trNum, natBits_zero]
  | pos p =>
    rw [hm] at hcast
    have hn : (p : ℕ) = n := hcast
    rw [← hn]
    exact trPosNum_eq_natBits p

private abbrev UnivΓ := TM2to1.Γ' PartrecToTM2.K' (fun _ => PartrecToTM2.Γ')

private instance instDecidableEqUnivΓ : DecidableEq UnivΓ := by
  unfold UnivΓ TM2to1.Γ'
  infer_instance

private def univCell (isBottom : Bool) (g : PartrecToTM2.Γ') : UnivΓ :=
  (isBottom, Function.update (fun _ => none) PartrecToTM2.K'.main (some g))

private def encTM (n : ℕ) : List UnivΓ :=
  TM2to1.trInit PartrecToTM2.K'.main (PartrecToTM2.trList [n])

private lemma encTM_eq (n : ℕ) :
    encTM n =
      univCell true PartrecToTM2.Γ'.cons ::
        (natBits n).reverse.map
          (fun b => univCell false (if b then PartrecToTM2.Γ'.bit1 else PartrecToTM2.Γ'.bit0)) := by
  unfold encTM
  rw [PartrecToTM2.trList, PartrecToTM2.trList, trNat_eq_natBits]
  have h : TM2to1.trInit PartrecToTM2.K'.main
      (((natBits n).map (fun b => if b then PartrecToTM2.Γ'.bit1 else PartrecToTM2.Γ'.bit0)) ++
        [PartrecToTM2.Γ'.cons]) =
      univCell true PartrecToTM2.Γ'.cons ::
        (((natBits n).map (fun b => if b then PartrecToTM2.Γ'.bit1 else PartrecToTM2.Γ'.bit0)).reverse).map
          (univCell false) := by
    unfold TM2to1.trInit univCell
    dsimp only
    rw [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append]
    rfl
  rw [h, List.map_reverse, List.map_map, ← List.map_reverse]
  rfl

private def univPartial (n : ℕ) : Part ℕ :=
  (Denumerable.ofNat Nat.Partrec.Code n).eval 0

private lemma partrec_univPartial : Partrec univPartial :=
  Nat.Partrec.Code.eval_part.comp (Computable.ofNat Nat.Partrec.Code) (Computable.const 0)

private lemma not_computable_univDom : ¬ ComputablePred (fun n : ℕ => (univPartial n).Dom) := by
  intro h
  rcases h with ⟨_, hf⟩
  have hc : ComputablePred (fun c : Nat.Partrec.Code => (c.eval 0).Dom) := by
    refine ComputablePred.of_eq (p := fun c : Nat.Partrec.Code => (univPartial (Encodable.encode c)).Dom) ?_ ?_
    · exact ⟨inferInstance, hf.comp Computable.encode⟩
    · intro c
      simp [univPartial, Denumerable.ofNat_encode]
  exact ComputablePred.halting_problem 0 hc

private theorem exists_universal_tm0 :
    ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (_ : Inhabited Λ)
      (M : TM0.Machine UnivΓ Λ),
      ∀ n : ℕ, (TM0.eval M (encTM n)).Dom ↔ (univPartial n).Dom := by
  classical
  have hpr : Nat.Partrec' (fun v : List.Vector ℕ 1 => univPartial v.head) :=
    Nat.Partrec'.part_iff₁.2 partrec_univPartial
  obtain ⟨c, hc⟩ := ToPartrec.Code.exists_code hpr
  let _ : Inhabited PartrecToTM2.Λ' := ⟨PartrecToTM2.trNormal c PartrecToTM2.Cont'.halt⟩
  let M₂ := PartrecToTM2.tr
  let M₁ := TM2to1.tr M₂
  let M₀ := TM1to0.tr M₁
  have hsupp₂ : TM2.Supports M₂ (PartrecToTM2.codeSupp c PartrecToTM2.Cont'.halt) :=
    PartrecToTM2.tr_supports c PartrecToTM2.Cont'.halt
  have hsupp₁ : TM1.Supports M₁ (TM2to1.trSupp M₂ (PartrecToTM2.codeSupp c PartrecToTM2.Cont'.halt)) :=
    TM2to1.tr_supports M₂ hsupp₂
  have hsupp₀ : TM0.Supports M₀
      ↑(TM1to0.trStmts M₁ (TM2to1.trSupp M₂ (PartrecToTM2.codeSupp c PartrecToTM2.Cont'.halt))) :=
    TM1to0.tr_supports M₁ hsupp₁
  let S := TM1to0.trStmts M₁ (TM2to1.trSupp M₂ (PartrecToTM2.codeSupp c PartrecToTM2.Cont'.halt))
  let Λf := { q // q ∈ S }
  have hdef : (default : TM1to0.Λ' M₁) ∈ S := hsupp₀.1
  let _ : Inhabited Λf := ⟨⟨default, hdef⟩⟩
  let idΓ : PointedMap UnivΓ UnivΓ := ⟨id, rfl⟩
  let g₁ : PointedMap (TM1to0.Λ' M₁) Λf :=
    ⟨fun q => if hq : q ∈ S then ⟨q, hq⟩ else ⟨default, hdef⟩,
      by rw [dif_pos hdef]; rfl⟩
  let g₂ : Λf → TM1to0.Λ' M₁ := Subtype.val
  let Mf : TM0.Machine UnivΓ Λf := M₀.map idΓ idΓ g₁ g₂
  refine ⟨Λf, inferInstance, inferInstance, inferInstance, Mf, fun n => ?_⟩
  have hmap_resp := TM0.Machine.map_respects (M := M₀) (f₁ := idΓ) (f₂ := idΓ)
    g₁ g₂ hsupp₀ (fun _ => rfl) (fun q hq => by
      have hq' : q ∈ S := Finset.mem_coe.1 hq
      dsimp only [g₁, g₂]
      rw [dif_pos hq'])
  have hinit_rel :
      (TM0.init (encTM n) : TM0.Cfg UnivΓ (TM1to0.Λ' M₁)).q ∈ (S : Set _) ∧
        TM0.Cfg.map idΓ g₁ (TM0.init (encTM n)) = TM0.init (encTM n) := by
    refine ⟨hdef, ?_⟩
    rw [TM0.map_init]
    simp [idΓ]
  have hdom_fin : (TM0.eval Mf (encTM n)).Dom ↔ (TM0.eval M₀ (encTM n)).Dom := by
    unfold TM0.eval
    change (StateTransition.eval (TM0.step Mf) (TM0.init (encTM n))).Dom ↔
      (StateTransition.eval (TM0.step M₀) (TM0.init (encTM n))).Dom
    exact StateTransition.tr_eval_dom hmap_resp hinit_rel
  have hdom₀₁ : (TM0.eval M₀ (encTM n)).Dom ↔ (TM1.eval M₁ (encTM n)).Dom := by
    rw [TM1to0.tr_eval]
  have hdom₁₂ : (TM1.eval M₁ (encTM n)).Dom ↔
      (TM2.eval M₂ PartrecToTM2.K'.main (PartrecToTM2.trList [n])).Dom :=
    TM2to1.tr_eval_dom M₂ PartrecToTM2.K'.main (PartrecToTM2.trList [n])
  have hinit₂ :
      TM2.init (Γ := fun _ : PartrecToTM2.K' => PartrecToTM2.Γ') (Λ := PartrecToTM2.Λ')
        (σ := Option PartrecToTM2.Γ') PartrecToTM2.K'.main (PartrecToTM2.trList [n]) =
      PartrecToTM2.init c [n] := by
    unfold TM2.init PartrecToTM2.init
    congr 1
    funext k
    cases k <;> rfl
  have hdom₂c :
      (TM2.eval M₂ PartrecToTM2.K'.main (PartrecToTM2.trList [n])).Dom ↔
        (ToPartrec.Code.eval c [n]).Dom := by
    unfold TM2.eval
    change (StateTransition.eval (TM2.step M₂)
      (TM2.init (Γ := fun _ : PartrecToTM2.K' => PartrecToTM2.Γ') (Λ := PartrecToTM2.Λ')
        (σ := Option PartrecToTM2.Γ') PartrecToTM2.K'.main (PartrecToTM2.trList [n]))).Dom ↔ _
    rw [hinit₂, PartrecToTM2.tr_eval c [n]]
    change (Part.map PartrecToTM2.halt (ToPartrec.Code.eval c [n])).Dom ↔ _
    rfl
  have hdomcu : (ToPartrec.Code.eval c [n]).Dom ↔ (univPartial n).Dom := by
    have hv := hc ⟨[n], rfl⟩
    change c.eval [n] = pure <$> univPartial n at hv
    rw [hv]
    change (Part.map pure (univPartial n)).Dom ↔ _
    rfl
  exact hdom_fin.trans (hdom₀₁.trans (hdom₁₂.trans (hdom₂c.trans hdomcu)))

/-! ### Section 2: Arithmetic of `V₂`, Binary-Bit Chains, and `SameOffsetPred` -/

private lemma V₂_zero : V₂ 0 = 0 := rfl

private lemma V₂_eq_of_ne_zero {x : ℕ} (hx : x ≠ 0) : V₂ x = 2 ^ x.factorization 2 := by
  simp [V₂, hx]

private lemma V₂_pos_iff {x : ℕ} : 0 < V₂ x ↔ 0 < x := by
  by_cases hx : x = 0
  · simp [hx, V₂]
  · rw [V₂_eq_of_ne_zero hx]
    exact ⟨fun _ => Nat.pos_of_ne_zero hx, fun _ => by positivity⟩

private lemma V₂_is_pow2 {x : ℕ} (hx : 0 < x) : ∃ e, V₂ x = 2 ^ e :=
  ⟨x.factorization 2, V₂_eq_of_ne_zero hx.ne'⟩

private lemma V₂_dvd (x : ℕ) : V₂ x ∣ x := by
  by_cases hx : x = 0
  · simp [hx, V₂]
  · rw [V₂_eq_of_ne_zero hx]
    exact Nat.ordProj_dvd x 2

private lemma V₂_le (x : ℕ) : V₂ x ≤ x := by
  by_cases hx : x = 0
  · simp [hx, V₂]
  · exact Nat.le_of_dvd (Nat.pos_of_ne_zero hx) (V₂_dvd x)

private lemma V₂_pow_two (k : ℕ) : V₂ (2 ^ k) = 2 ^ k := by
  rw [V₂_eq_of_ne_zero (by positivity)]
  simp [Nat.Prime.factorization_pow Nat.prime_two]

private lemma isPow2_iff {p : ℕ} : (p ≠ 0 ∧ V₂ p = p) ↔ ∃ k, p = 2 ^ k := by
  constructor
  · rintro ⟨hp, hV⟩
    refine ⟨p.factorization 2, ?_⟩
    rw [V₂_eq_of_ne_zero hp] at hV
    exact hV.symm
  · rintro ⟨k, rfl⟩
    exact ⟨by positivity, V₂_pow_two k⟩

private lemma pow_two_dvd_iff_le_V₂ {k m : ℕ} (hm : m ≠ 0) : 2 ^ k ∣ m ↔ 2 ^ k ≤ V₂ m := by
  rw [V₂_eq_of_ne_zero hm, Nat.pow_le_pow_iff_right (by norm_num : 1 < 2),
    Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hm]

private lemma mult_iff {k m : ℕ} : (m = 0 ∨ 2 ^ k ≤ V₂ m) ↔ 2 ^ k ∣ m := by
  by_cases hm : m = 0
  · simp [hm]
  · simp [hm, pow_two_dvd_iff_le_V₂ hm]

private lemma nextMult_iff {k m m' : ℕ} (hm : 2 ^ k ∣ m) :
    (2 ^ k ∣ m' ∧ m < m' ∧ ∀ z, m < z → z < m' → ¬ (2 ^ k ∣ z)) ↔ m' = m + 2 ^ k := by
  constructor
  · rintro ⟨hm', hlt, hmin⟩
    have hpos : 0 < 2 ^ k := by positivity
    have hle : m + 2 ^ k ≤ m' := by
      have hdvd : 2 ^ k ∣ m' - m := Nat.dvd_sub hm' hm
      have hsub_pos : 0 < m' - m := Nat.sub_pos_of_lt hlt
      have := Nat.le_of_dvd hsub_pos hdvd
      omega
    have hge : m' ≤ m + 2 ^ k := by
      by_contra hgt
      have hgt' : m + 2 ^ k < m' := by omega
      exact hmin (m + 2 ^ k) (by omega) hgt' (dvd_add hm (dvd_refl _))
    omega
  · rintro rfl
    refine ⟨dvd_add hm (dvd_refl _), Nat.lt_add_of_pos_right (by positivity), ?_⟩
    intro z h1 h2 hz
    have hdvd : 2 ^ k ∣ z - m := Nat.dvd_sub hz hm
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega

private lemma two_mul_dvd_of_pow_two_lt {a b : ℕ}
    (ha : ∃ i, a = 2 ^ i) (hb : ∃ j, b = 2 ^ j) (hlt : a < b) : 2 * a ∣ b := by
  rcases ha with ⟨i, rfl⟩
  rcases hb with ⟨j, rfl⟩
  have hij : i < j := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 hlt
  have h1 : 2 * 2 ^ i = 2 ^ (i + 1) := by ring
  rw [h1]
  exact Nat.pow_dvd_pow 2 hij

private lemma V₂_add_of_two_mul_dvd {x q : ℕ} (hq : ∃ e, q = 2 ^ e) (hdvd : 2 * q ∣ x) :
    V₂ (x + q) = q := by
  rcases hq with ⟨e, rfl⟩
  have hpos : 0 < 2 ^ e := by positivity
  have hne : x + 2 ^ e ≠ 0 := by omega
  have hdvd1 : 2 ^ e ∣ x + 2 ^ e :=
    dvd_add (dvd_trans (dvd_mul_left _ _) hdvd) (dvd_refl _)
  have hndvd2 : ¬ (2 ^ (e + 1) ∣ x + 2 ^ e) := by
    intro h
    have h2x : 2 ^ (e + 1) ∣ x := by
      rwa [show 2 ^ (e + 1) = 2 * 2 ^ e by ring]
    have h2q : 2 ^ (e + 1) ∣ 2 ^ e := (Nat.dvd_add_right h2x).1 h
    have := Nat.le_of_dvd hpos h2q
    have : 2 ^ (e + 1) = 2 * 2 ^ e := by ring
    omega
  have hle : e ≤ (x + 2 ^ e).factorization 2 :=
    (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hne).1 hdvd1
  have hlt : ¬ (e + 1 ≤ (x + 2 ^ e).factorization 2) := by
    intro h
    exact hndvd2 ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hne).2 h)
  have heq : (x + 2 ^ e).factorization 2 = e := by omega
  rw [V₂_eq_of_ne_zero hne, heq]

private lemma V₂_add_lt_of_lt {x q t : ℕ} (hq : ∃ e, q = 2 ^ e) (hdvd : q ∣ x)
    (ht0 : 0 < t) (htq : t < q) : V₂ (x + t) < q := by
  rcases hq with ⟨e, rfl⟩
  by_contra hge
  push Not at hge
  have hne : x + t ≠ 0 := by omega
  have hdt : 2 ^ e ∣ x + t := (pow_two_dvd_iff_le_V₂ hne).2 hge
  have hd : 2 ^ e ∣ t := (Nat.dvd_add_right hdvd).1 hdt
  have := Nat.le_of_dvd ht0 hd
  omega

private lemma two_mul_V₂_dvd_sub_V₂ {d : ℕ} (hd : 0 < d) : 2 * V₂ d ∣ d - V₂ d := by
  have hdvd : V₂ d ∣ d := V₂_dvd d
  obtain ⟨e, he⟩ := V₂_is_pow2 hd
  have hndvd : ¬ (2 ^ (e + 1) ∣ d) := by
    intro h
    have hle : e + 1 ≤ d.factorization 2 :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hd.ne').1 h
    have hV : V₂ d = 2 ^ d.factorization 2 := V₂_eq_of_ne_zero hd.ne'
    rw [he] at hV
    have heq : e = d.factorization 2 := Nat.pow_right_injective (by norm_num : 2 ≤ 2) hV
    omega
  obtain ⟨r, hr⟩ := hdvd
  rw [he] at hr ⊢
  have hodd : r % 2 = 1 := by
    by_contra h
    have h2 : 2 ∣ r := Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨s, rfl⟩ := h2
    apply hndvd
    refine ⟨s, ?_⟩
    rw [hr]
    ring
  refine ⟨r / 2, ?_⟩
  have hsub : 2 ^ e * r - 2 ^ e = 2 ^ e * (r - 1) := by
    rw [Nat.mul_sub_left_distrib, mul_one]
  rw [hr, hsub]
  have hr1 : r - 1 = 2 * (r / 2) := by omega
  rw [hr1]
  ring

private lemma sum_pow_two_range (k : ℕ) :
    ((Finset.range k).image (fun e => 2 ^ e)).sum id = 2 ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.range_add_one, Finset.image_insert, Finset.sum_insert]
    · rw [ih, id_eq]
      have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
      have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
      omega
    · simp only [Finset.mem_image, Finset.mem_range]
      rintro ⟨e, he, h⟩
      have heq : e = k := Nat.pow_right_injective (by norm_num : 2 ≤ 2) h
      omega

private def IsChain (p m n : ℕ) (A : Finset ℕ) : Prop :=
  m ∈ A ∧ n ∈ A ∧ (∀ x ∈ A, m ≤ x ∧ x ≤ n) ∧
  (∀ x ∈ A, ∀ y ∈ A, x < y → (∀ z ∈ A, ¬(x < z ∧ z < y)) →
    0 < V₂ y ∧ V₂ y < p ∧ (x ≠ m → V₂ y < V₂ x) ∧ (∀ z, x < z → z < y → V₂ z < V₂ y))

private def SameOffsetPred (p m n m' n' : ℕ) : Prop :=
  ∃ A A' : Finset ℕ, IsChain p m n A ∧ IsChain p m' n' A' ∧
    ∀ q, (∃ x ∈ A, x ≠ m ∧ V₂ x = q) ↔ (∃ x' ∈ A', x' ≠ m' ∧ V₂ x' = q)

private lemma chain_sound_aux :
    ∀ (N : ℕ) {k m n : ℕ} {A : Finset ℕ}, A.card = N → 2 ^ k ∣ m → IsChain (2 ^ k) m n A →
      m ≤ n ∧
      (∀ u ∈ A.erase m, V₂ n ≤ V₂ u ∧ ∃ e < k, V₂ u = 2 ^ e) ∧
      n - m = ((A.erase m).image V₂).sum id := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro k m n A hcard hm hA
    rcases hA with ⟨hmA, hnA, hbounds, hstep⟩
    have hmn : m ≤ n := (hbounds n hnA).1
    by_cases heq : n = m
    · subst heq
      have hAeq : A = {n} := by
        ext x
        simp only [Finset.mem_singleton]
        exact ⟨fun hx => le_antisymm (hbounds x hx).2 (hbounds x hx).1, fun h => h ▸ hmA⟩
      rw [hAeq, Finset.erase_singleton]
      simp
    · have hmn_lt : m < n := lt_of_le_of_ne hmn (Ne.symm heq)
      let A' := A.erase n
      have hmA' : m ∈ A' := Finset.mem_erase.2 ⟨Ne.symm heq, hmA⟩
      have hA'_ne : A'.Nonempty := ⟨m, hmA'⟩
      let x := A'.max' hA'_ne
      have hxA' : x ∈ A' := Finset.max'_mem A' hA'_ne
      have hxA : x ∈ A := Finset.mem_of_mem_erase hxA'
      have hx_ne_n : x ≠ n := (Finset.mem_erase.1 hxA').1
      have hxn : x < n := lt_of_le_of_ne (hbounds x hxA).2 hx_ne_n
      have hconsec : ∀ z ∈ A, ¬(x < z ∧ z < n) := by
        intro z hz ⟨hxz, hzn⟩
        have hzA' : z ∈ A' := Finset.mem_erase.2 ⟨hzn.ne, hz⟩
        have hzx : z ≤ x := Finset.le_max' A' z hzA'
        omega
      have hchain' : IsChain (2 ^ k) m x A' := by
        refine ⟨hmA', hxA', ?_, ?_⟩
        · intro u hu
          exact ⟨(hbounds u (Finset.mem_of_mem_erase hu)).1, Finset.le_max' A' u hu⟩
        · intro u hu v hv huv hmid
          apply hstep u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv) huv
          intro z hz ⟨huz, hzv⟩
          have hvx : v ≤ x := Finset.le_max' A' v hv
          have hz_ne_n : z ≠ n := by omega
          exact hmid z (Finset.mem_erase.2 ⟨hz_ne_n, hz⟩) ⟨huz, hzv⟩
      have hcard' : A'.card < N := by
        rw [← hcard]
        exact Finset.card_erase_lt_of_mem hnA
      obtain ⟨hmx, hIH_u, hIH_sum⟩ := ih A'.card hcard' rfl hm hchain'
      obtain ⟨hVn_pos, hVn_lt, hVn_dec, hVn_mid⟩ := hstep x hxA n hnA hxn hconsec
      have hVn_pow : ∃ e, V₂ n = 2 ^ e := V₂_is_pow2 (by omega)
      have h2Vn_dvd_x : 2 * V₂ n ∣ x := by
        by_cases hxm : x = m
        · subst hxm
          exact dvd_trans (two_mul_dvd_of_pow_two_lt hVn_pow ⟨k, rfl⟩ hVn_lt) hm
        · have hVx_pow : ∃ e, V₂ x = 2 ^ e := V₂_is_pow2 (by omega)
          exact dvd_trans (two_mul_dvd_of_pow_two_lt hVn_pow hVx_pow (hVn_dec hxm)) (V₂_dvd x)
      have hn_eq : n = x + V₂ n := by
        have hle : x + V₂ n ≤ n := by
          have hdvd_x : V₂ n ∣ x := dvd_trans (dvd_mul_left _ _) h2Vn_dvd_x
          have hdvd_sub : V₂ n ∣ n - x := Nat.dvd_sub (V₂_dvd n) hdvd_x
          have := Nat.le_of_dvd (by omega) hdvd_sub
          omega
        have hge : n ≤ x + V₂ n := by
          by_contra hgt
          have hlt' : x + V₂ n < n := by omega
          have hVadd := V₂_add_of_two_mul_dvd hVn_pow h2Vn_dvd_x
          have := hVn_mid (x + V₂ n) (by omega) hlt'
          omega
        omega
      have hVn_not_mem : V₂ n ∉ (A'.erase m).image V₂ := by
        simp only [Finset.mem_image]
        rintro ⟨u, hu, hu_eq⟩
        have hxm : x ≠ m := by
          intro hxm'
          have hu_le : u ≤ x := Finset.le_max' A' u (Finset.mem_of_mem_erase hu)
          have hu_ge : m ≤ u := (hbounds u (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu))).1
          have hu_ne : u ≠ m := (Finset.mem_erase.1 hu).1
          omega
        have hVx_le : V₂ x ≤ V₂ u := (hIH_u u hu).1
        have hVn_lt_x : V₂ n < V₂ x := hVn_dec hxm
        omega
      have herase_eq : A.erase m = insert n (A'.erase m) := by
        ext u
        simp only [A', Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨hum, huA⟩
          by_cases hun : u = n
          · exact Or.inl hun
          · exact Or.inr ⟨hum, hun, huA⟩
        · rintro (rfl | ⟨hum, _, huA⟩)
          · exact ⟨heq, hnA⟩
          · exact ⟨hum, huA⟩
      have hVn_ek : ∃ e < k, V₂ n = 2 ^ e := by
        rcases hVn_pow with ⟨e, he⟩
        refine ⟨e, ?_, he⟩
        rw [he] at hVn_lt
        exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 hVn_lt
      refine ⟨hmn, ?_, ?_⟩
      · intro u hu
        rw [herase_eq, Finset.mem_insert] at hu
        rcases hu with rfl | hu'
        · exact ⟨le_refl _, hVn_ek⟩
        · have hxm : x ≠ m := by
            intro hxm'
            have hu_le : u ≤ x := Finset.le_max' A' u (Finset.mem_of_mem_erase hu')
            have hu_ge : m ≤ u := (hbounds u (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu'))).1
            have hu_ne : u ≠ m := (Finset.mem_erase.1 hu').1
            omega
          exact ⟨le_of_lt (lt_of_lt_of_le (hVn_dec hxm) (hIH_u u hu').1), (hIH_u u hu').2⟩
      · rw [herase_eq, Finset.image_insert, Finset.sum_insert hVn_not_mem, id_eq, ← hIH_sum]
        omega

private lemma chain_sound {k m n : ℕ} {A : Finset ℕ} (hm : 2 ^ k ∣ m) (hA : IsChain (2 ^ k) m n A) :
    m ≤ n ∧ n < m + 2 ^ k ∧ n - m = ((A.erase m).image V₂).sum id := by
  obtain ⟨hmn, hu, hsum⟩ := chain_sound_aux A.card rfl hm hA
  have hsub : (A.erase m).image V₂ ⊆ (Finset.range k).image (fun e => 2 ^ e) := by
    intro q hq
    simp only [Finset.mem_image, Finset.mem_range] at hq ⊢
    rcases hq with ⟨u, huA, rfl⟩
    obtain ⟨_, e, hek, heq⟩ := hu u huA
    exact ⟨e, hek, heq.symm⟩
  have hsum_le : ((A.erase m).image V₂).sum id ≤ 2 ^ k - 1 := by
    calc ((A.erase m).image V₂).sum id
        ≤ ((Finset.range k).image (fun e => 2 ^ e)).sum id :=
          Finset.sum_le_sum_of_subset hsub
      _ = 2 ^ k - 1 := sum_pow_two_range k
  have hpos : 0 < 2 ^ k := by positivity
  exact ⟨hmn, by omega, hsum⟩

private def binChain (m : ℕ) : ℕ → Finset ℕ
  | 0 => {m}
  | d + 1 => insert (m + (d + 1)) (binChain m ((d + 1) - V₂ (d + 1)))
termination_by d => d
decreasing_by
  have hpos : 0 < V₂ (d + 1) := V₂_pos_iff.2 (Nat.succ_pos d)
  omega

private def binBits : ℕ → Finset ℕ
  | 0 => ∅
  | d + 1 => insert (V₂ (d + 1)) (binBits ((d + 1) - V₂ (d + 1)))
termination_by d => d
decreasing_by
  have hpos : 0 < V₂ (d + 1) := V₂_pos_iff.2 (Nat.succ_pos d)
  omega

private lemma binChain_spec :
    ∀ (d : ℕ) {k m : ℕ}, 2 ^ k ∣ m → d < 2 ^ k →
      IsChain (2 ^ k) m (m + d) (binChain m d) ∧
      ((binChain m d).erase m).image V₂ = binBits d := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro k m hm hdk
    cases d with
    | zero =>
      rw [binChain, binBits]
      refine ⟨⟨by simp, by simp, ?_, ?_⟩, by simp⟩
      · intro x hx
        simp only [Finset.mem_singleton] at hx
        omega
      · intro x hx y hy hxy
        simp only [Finset.mem_singleton] at hx hy
        omega
    | succ d' =>
      set d := d' + 1
      have hd_pos : 0 < d := Nat.succ_pos d'
      have hq_pos : 0 < V₂ d := V₂_pos_iff.2 hd_pos
      have hq_le : V₂ d ≤ d := V₂_le d
      have hq_pow : ∃ e, V₂ d = 2 ^ e := V₂_is_pow2 hd_pos
      set r := d - V₂ d
      have hr_lt : r < d := by omega
      have h2q_r : 2 * V₂ d ∣ r := two_mul_V₂_dvd_sub_V₂ hd_pos
      have h2q_m : 2 * V₂ d ∣ m :=
        dvd_trans (two_mul_dvd_of_pow_two_lt hq_pow ⟨k, rfl⟩ (lt_of_le_of_lt hq_le hdk)) hm
      have h2q_mr : 2 * V₂ d ∣ m + r := dvd_add h2q_m h2q_r
      have hmd_eq : m + d = (m + r) + V₂ d := by omega
      have hVmd : V₂ (m + d) = V₂ d := by
        rw [hmd_eq]
        exact V₂_add_of_two_mul_dvd hq_pow h2q_mr
      obtain ⟨hchain_r, hbits_r⟩ := ih r hr_lt hm (lt_trans hr_lt hdk)
      have hbc : binChain m d = insert (m + d) (binChain m r) := by
        show binChain m (d' + 1) = insert (m + (d' + 1)) (binChain m ((d' + 1) - V₂ (d' + 1)))
        rw [binChain]
      have hbb : binBits d = insert (V₂ d) (binBits r) := by
        show binBits (d' + 1) = insert (V₂ (d' + 1)) (binBits ((d' + 1) - V₂ (d' + 1)))
        rw [binBits]
      rcases hchain_r with ⟨hm_r, hmr_r, hbounds_r, hstep_r⟩
      rw [hbc, hbb]
      constructor
      · refine ⟨Finset.mem_insert_of_mem hm_r, Finset.mem_insert_self _ _, ?_, ?_⟩
        · intro x hx
          rcases Finset.mem_insert.1 hx with rfl | hx'
          · omega
          · have := hbounds_r x hx'
            omega
        · intro x hx y hy hxy hmid
          rcases Finset.mem_insert.1 hy with rfl | hy'
          · rcases Finset.mem_insert.1 hx with rfl | hx'
            · omega
            · have hx_le : x ≤ m + r := (hbounds_r x hx').2
              have hx_eq : x = m + r := by
                by_contra hne
                exact hmid (m + r) (Finset.mem_insert_of_mem hmr_r) ⟨by omega, by omega⟩
              subst hx_eq
              rw [hVmd]
              refine ⟨hq_pos, lt_of_le_of_lt hq_le hdk, ?_, ?_⟩
              · intro hne_m
                have hr_pos : 0 < r := by omega
                have h2q_V : 2 * V₂ d ≤ V₂ (m + r) := by
                  rcases hq_pow with ⟨e, he⟩
                  have h2q_eq : 2 * 2 ^ e = 2 ^ (e + 1) := by ring
                  rw [he, h2q_eq] at h2q_mr ⊢
                  exact (pow_two_dvd_iff_le_V₂ (by omega)).1 h2q_mr
                omega
              · intro z hz1 hz2
                have hz_eq : z = (m + r) + (z - (m + r)) := by omega
                rw [hz_eq]
                exact V₂_add_lt_of_lt hq_pow (dvd_trans (dvd_mul_left _ _) h2q_mr)
                  (by omega) (by omega)
          · rcases Finset.mem_insert.1 hx with rfl | hx'
            · have := (hbounds_r y hy').2
              omega
            · exact hstep_r x hx' y hy' hxy (fun z hz => hmid z (Finset.mem_insert_of_mem hz))
      · have hne_m : m + d ≠ m := by omega
        rw [Finset.erase_insert_of_ne hne_m, Finset.image_insert, hVmd, hbits_r]

private lemma sameOffsetPred_iff {k m n m' n' : ℕ}
    (hm : 2 ^ k ∣ m) (hm' : 2 ^ k ∣ m') :
    SameOffsetPred (2 ^ k) m n m' n' ↔
      m ≤ n ∧ n < m + 2 ^ k ∧ m' ≤ n' ∧ n' < m' + 2 ^ k ∧ n - m = n' - m' := by
  constructor
  · rintro ⟨A, A', hA, hA', hbits⟩
    obtain ⟨h1, h2, hsum⟩ := chain_sound hm hA
    obtain ⟨h1', h2', hsum'⟩ := chain_sound hm' hA'
    have himg : (A.erase m).image V₂ = (A'.erase m').image V₂ := by
      ext q
      simp only [Finset.mem_image, Finset.mem_erase]
      constructor
      · rintro ⟨x, ⟨hxm, hxA⟩, rfl⟩
        obtain ⟨x', hx'A', hx'm', hV⟩ := (hbits (V₂ x)).1 ⟨x, hxA, hxm, rfl⟩
        exact ⟨x', ⟨hx'm', hx'A'⟩, hV⟩
      · rintro ⟨x', ⟨hx'm', hx'A'⟩, rfl⟩
        obtain ⟨x, hxA, hxm, hV⟩ := (hbits (V₂ x')).2 ⟨x', hx'A', hx'm', rfl⟩
        exact ⟨x, ⟨hxm, hxA⟩, hV⟩
    exact ⟨h1, h2, h1', h2', by rw [hsum, himg, ← hsum']⟩
  · rintro ⟨h1, h2, h1', h2', hsub⟩
    set d := n - m
    have hn_eq : n = m + d := by omega
    have hn'_eq : n' = m' + d := by omega
    have hdk : d < 2 ^ k := by omega
    obtain ⟨hA, hbitsA⟩ := binChain_spec d hm hdk
    obtain ⟨hA', hbitsA'⟩ := binChain_spec d hm' hdk
    rw [hn_eq, hn'_eq]
    refine ⟨binChain m d, binChain m' d, hA, hA', fun q => ?_⟩
    have hq : q ∈ ((binChain m d).erase m).image V₂ ↔ q ∈ ((binChain m' d).erase m').image V₂ := by
      rw [hbitsA, hbitsA']
    simpa [Finset.mem_image, Finset.mem_erase, and_assoc, and_left_comm] using hq

/-! ### Section 3: `WS1S + V₂` Formula Combinators and Core Arithmetic Formulas -/

private def liftFin {m n : ℕ} (f : Fin m → Fin n) : Fin (m + 1) → Fin (n + 1) :=
  Fin.cases 0 (fun i => (f i).succ)

private lemma comp_liftFin {α : Type*} {m n : ℕ} (f : Fin m → Fin n) (x : α) (v : Fin n → α) :
    Fin.cons x v ∘ liftFin f = Fin.cons x (v ∘ f) := by
  funext i
  refine Fin.cases rfl (fun _ => rfl) i

private def wkTerm {n₁ n₂ : ℕ} (f : Fin n₁ → Fin n₂) : Term n₁ → Term n₂
  | .var i => .var (f i)
  | .succ t => .succ (wkTerm f t)
  | .val₂ t => .val₂ (wkTerm f t)

private lemma eval_wkTerm {n₁ n₂ : ℕ} (f : Fin n₁ → Fin n₂) (t : Term n₁) (v : Fin n₂ → ℕ) :
    (wkTerm f t).eval v = t.eval (v ∘ f) := by
  induction t with
  | var i => rfl
  | succ t ih => simp [wkTerm, Term.eval, ih]
  | val₂ t ih => simp [wkTerm, Term.eval, ih]

private def wkFormula {n₁ n₂ s₁ s₂ : ℕ} (fn : Fin n₁ → Fin n₂) (fs : Fin s₁ → Fin s₂) :
    Formula n₁ s₁ → Formula n₂ s₂
  | .equal t u => .equal (wkTerm fn t) (wkTerm fn u)
  | .member t j => .member (wkTerm fn t) (fs j)
  | .neg ψ => .neg (wkFormula fn fs ψ)
  | .conj ψ θ => .conj (wkFormula fn fs ψ) (wkFormula fn fs θ)
  | .exNat ψ => .exNat (wkFormula (liftFin fn) fs ψ)
  | .exSet ψ => .exSet (wkFormula fn (liftFin fs) ψ)

private lemma holds_wkFormula {n₁ n₂ s₁ s₂ : ℕ}
    (fn : Fin n₁ → Fin n₂) (fs : Fin s₁ → Fin s₂) (φ : Formula n₁ s₁)
    (v : Fin n₂ → ℕ) (V : Fin s₂ → Finset ℕ) :
    (wkFormula fn fs φ).holds v V ↔ φ.holds (v ∘ fn) (V ∘ fs) := by
  induction φ generalizing n₂ s₂ with
  | equal t u => simp [wkFormula, Formula.holds, eval_wkTerm]
  | member t j => simp [wkFormula, Formula.holds, eval_wkTerm]
  | neg ψ ih => simp [wkFormula, Formula.holds, ih]
  | conj ψ θ ih₁ ih₂ => simp [wkFormula, Formula.holds, ih₁, ih₂]
  | exNat ψ ih =>
    simp only [wkFormula, Formula.holds]
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨x, by simpa [comp_liftFin] using (ih (liftFin fn) fs (Fin.cons x v) V).1 hx⟩
    · rintro ⟨x, hx⟩
      exact ⟨x, (ih (liftFin fn) fs (Fin.cons x v) V).2 (by simpa [comp_liftFin] using hx)⟩
  | exSet ψ ih =>
    simp only [wkFormula, Formula.holds]
    constructor
    · rintro ⟨X, hX⟩
      exact ⟨X, by simpa [comp_liftFin] using (ih fn (liftFin fs) v (Fin.cons X V)).1 hX⟩
    · rintro ⟨X, hX⟩
      exact ⟨X, (ih fn (liftFin fs) v (Fin.cons X V)).2 (by simpa [comp_liftFin] using hX)⟩

private def trueF {n s : ℕ} : Formula n s := .exNat (.equal (.var 0) (.var 0))
private def falseF {n s : ℕ} : Formula n s := .neg trueF
private def disjF {n s : ℕ} (φ ψ : Formula n s) : Formula n s := .neg (.conj (.neg φ) (.neg ψ))
private def impF {n s : ℕ} (φ ψ : Formula n s) : Formula n s := .neg (.conj φ (.neg ψ))
private def iffF {n s : ℕ} (φ ψ : Formula n s) : Formula n s := .conj (impF φ ψ) (impF ψ φ)
private def allNat {n s : ℕ} (φ : Formula (n + 1) s) : Formula n s := .neg (.exNat (.neg φ))
private def allSet {n s : ℕ} (φ : Formula n (s + 1)) : Formula n s := .neg (.exSet (.neg φ))

private lemma holds_trueF {n s : ℕ} (v : Fin n → ℕ) (V : Fin s → Finset ℕ) :
    (trueF : Formula n s).holds v V ↔ True := by
  simp [trueF, Formula.holds, Term.eval]

private lemma holds_falseF {n s : ℕ} (v : Fin n → ℕ) (V : Fin s → Finset ℕ) :
    (falseF : Formula n s).holds v V ↔ False := by
  simp [falseF, Formula.holds, holds_trueF]

private lemma holds_disjF {n s : ℕ} (φ ψ : Formula n s) (v : Fin n → ℕ) (V : Fin s → Finset ℕ) :
    (disjF φ ψ).holds v V ↔ φ.holds v V ∨ ψ.holds v V := by
  simp [disjF, Formula.holds]
  tauto

private lemma holds_impF {n s : ℕ} (φ ψ : Formula n s) (v : Fin n → ℕ) (V : Fin s → Finset ℕ) :
    (impF φ ψ).holds v V ↔ (φ.holds v V → ψ.holds v V) := by
  simp [impF, Formula.holds, imp_iff_not_or]

private lemma holds_iffF {n s : ℕ} (φ ψ : Formula n s) (v : Fin n → ℕ) (V : Fin s → Finset ℕ) :
    (iffF φ ψ).holds v V ↔ (φ.holds v V ↔ ψ.holds v V) := by
  simp [iffF, Formula.holds, holds_impF]
  tauto

private lemma holds_allNat {n s : ℕ} (φ : Formula (n + 1) s) (v : Fin n → ℕ) (V : Fin s → Finset ℕ) :
    (allNat φ).holds v V ↔ ∀ x, φ.holds (Fin.cons x v) V := by
  simp [allNat, Formula.holds]

private lemma holds_allSet {n s : ℕ} (φ : Formula n (s + 1)) (v : Fin n → ℕ) (V : Fin s → Finset ℕ) :
    (allSet φ).holds v V ↔ ∀ X, φ.holds v (Fin.cons X V) := by
  simp [allSet, Formula.holds]

private def bigConj {n s : ℕ} : List (Formula n s) → Formula n s
  | [] => trueF
  | φ :: rest => .conj φ (bigConj rest)

private def bigDisj {n s : ℕ} : List (Formula n s) → Formula n s
  | [] => falseF
  | φ :: rest => disjF φ (bigDisj rest)

private lemma holds_bigConj {n s : ℕ} (L : List (Formula n s)) (v : Fin n → ℕ) (V : Fin s → Finset ℕ) :
    (bigConj L).holds v V ↔ ∀ φ ∈ L, φ.holds v V := by
  induction L with
  | nil => simp [bigConj, holds_trueF]
  | cons φ rest ih => simp [bigConj, Formula.holds, ih]

private lemma holds_bigDisj {n s : ℕ} (L : List (Formula n s)) (v : Fin n → ℕ) (V : Fin s → Finset ℕ) :
    (bigDisj L).holds v V ↔ ∃ φ ∈ L, φ.holds v V := by
  induction L with
  | nil => simp [bigDisj, holds_falseF]
  | cons φ rest ih => simp [bigDisj, holds_disjF, ih]

private def exSets {n : ℕ} : ∀ {s : ℕ}, Formula n s → Formula n 0
  | 0, φ => φ
  | _ + 1, φ => exSets (.exSet φ)

private lemma holds_exSets {n : ℕ} : ∀ {s : ℕ} (φ : Formula n s) (v : Fin n → ℕ),
    (exSets φ).holds v Fin.elim0 ↔ ∃ V : Fin s → Finset ℕ, φ.holds v V
  | 0, φ, v => by
    simp only [exSets]
    exact ⟨fun h => ⟨Fin.elim0, h⟩, fun ⟨V, hV⟩ => by rwa [Subsingleton.elim Fin.elim0 V]⟩
  | s + 1, φ, v => by
    rw [exSets, holds_exSets]
    constructor
    · rintro ⟨V, X, h⟩
      exact ⟨Fin.cons X V, h⟩
    · rintro ⟨V, h⟩
      have heq : Fin.cons (V 0) (V ∘ Fin.succ) = V := by
        funext i; exact Fin.cases rfl (fun _ => rfl) i
      exact ⟨V ∘ Fin.succ, V 0, by rwa [heq]⟩

private lemma code_exSets {n : ℕ} : ∀ {s : ℕ} (φ : Formula n s),
    (exSets φ).code = (Nat.pair 5)^[s] φ.code
  | 0, _ => rfl
  | s + 1, φ => by
    rw [exSets, code_exSets, Function.iterate_succ_apply]
    rfl

private def exNats {s : ℕ} : ∀ {n : ℕ}, Formula n s → Formula 0 s
  | 0, φ => φ
  | _ + 1, φ => exNats (.exNat φ)

private lemma holds_exNats {s : ℕ} : ∀ {n : ℕ} (φ : Formula n s) (V : Fin s → Finset ℕ),
    (exNats φ).holds Fin.elim0 V ↔ ∃ v : Fin n → ℕ, φ.holds v V
  | 0, φ, V => by
    simp only [exNats]
    exact ⟨fun h => ⟨Fin.elim0, h⟩, fun ⟨v, hv⟩ => by rwa [Subsingleton.elim Fin.elim0 v]⟩
  | n + 1, φ, V => by
    rw [exNats, holds_exNats]
    constructor
    · rintro ⟨v, x, h⟩
      exact ⟨Fin.cons x v, h⟩
    · rintro ⟨v, h⟩
      have heq : Fin.cons (v 0) (v ∘ Fin.succ) = v := by
        funext i; exact Fin.cases rfl (fun _ => rfl) i
      exact ⟨v ∘ Fin.succ, v 0, by rwa [heq]⟩

private lemma code_exNats {s : ℕ} : ∀ {n : ℕ} (φ : Formula n s),
    (exNats φ).code = (Nat.pair 4)^[n] φ.code
  | 0, _ => rfl
  | n + 1, φ => by
    rw [exNats, code_exNats, Function.iterate_succ_apply]
    rfl

private def iterSucc {n : ℕ} : ℕ → Term n → Term n
  | 0, t => t
  | k + 1, t => .succ (iterSucc k t)

private lemma eval_iterSucc {n : ℕ} (k : ℕ) (t : Term n) (v : Fin n → ℕ) :
    (iterSucc k t).eval v = t.eval v + k := by
  induction k with
  | zero => simp [iterSucc]
  | succ k ih =>
    simp [iterSucc, Term.eval, ih]
    omega

private lemma code_iterSucc {n : ℕ} (k : ℕ) (t : Term n) :
    (iterSucc k t).code = (Nat.pair 1)^[k] t.code := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterSucc, Term.code, ih, Function.iterate_succ_apply']

/-! #### Core `WS1S + V₂` Arithmetic Formulas -/

private def isZeroT {n s : ℕ} (t : Term n) : Formula n s :=
  allNat (.neg (.equal (.succ (.var 0)) (wkTerm Fin.succ t)))

private lemma holds_isZeroT {n s : ℕ} (t : Term n) (v : Fin n → ℕ) (V : Fin s → Finset ℕ) :
    (isZeroT t).holds v V ↔ t.eval v = 0 := by
  simp only [isZeroT, holds_allNat, Formula.holds, Term.eval, eval_wkTerm]
  have hcomp : ∀ y, Fin.cons y v ∘ Fin.succ = v := fun _ => rfl
  simp only [hcomp]
  constructor
  · intro h
    cases hval : t.eval v with
    | zero => rfl
    | succ k => exact absurd hval.symm (h k)
  · intro h y hy
    omega

private def leT {n s : ℕ} (t u : Term n) : Formula n s :=
  allSet (impF
    (.conj (.member u 0)
      (allNat (impF (.member (.succ (.var 0)) 0) (.member (.var 0) 0))))
    (.member t 0))

private lemma holds_leT {n s : ℕ} (t u : Term n) (v : Fin n → ℕ) (V : Fin s → Finset ℕ) :
    (leT t u).holds v V ↔ t.eval v ≤ u.eval v := by
  simp only [leT, holds_allSet, holds_impF, Formula.holds, holds_allNat, Term.eval,
    Fin.cons_zero]
  constructor
  · intro h
    have hmem := h (Finset.range (u.eval v + 1)) ⟨Finset.mem_range.2 (by omega), fun z hz => by
      simp only [Finset.mem_range] at hz ⊢; omega⟩
    exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hmem)
  · intro hle X ⟨huX, hdown⟩
    have hreach : ∀ d, u.eval v - d ∈ X := by
      intro d
      induction d with
      | zero => simpa using huX
      | succ d ih =>
        by_cases hd : d < u.eval v
        · have hstep : (u.eval v - (d + 1)).succ = u.eval v - d := by omega
          exact hdown (u.eval v - (d + 1)) (hstep ▸ ih)
        · have : u.eval v - (d + 1) = u.eval v - d := by omega
          rwa [this]
    have heq : u.eval v - (u.eval v - t.eval v) = t.eval v := by omega
    rw [← heq]
    exact hreach (u.eval v - t.eval v)

private def ltT {n s : ℕ} (t u : Term n) : Formula n s :=
  leT (.succ t) u

private lemma holds_ltT {n s : ℕ} (t u : Term n) (v : Fin n → ℕ) (V : Fin s → Finset ℕ) :
    (ltT t u).holds v V ↔ t.eval v < u.eval v := by
  simp [ltT, holds_leT, Term.eval]

private def pow2F : Formula 1 0 :=
  .conj (.neg (isZeroT (.var 0))) (.equal (.val₂ (.var 0)) (.var 0))

private lemma holds_pow2F (v : Fin 1 → ℕ) (V : Fin 0 → Finset ℕ) :
    pow2F.holds v V ↔ ∃ k, v 0 = 2 ^ k := by
  simp only [pow2F, Formula.holds, holds_isZeroT, Term.eval]
  exact isPow2_iff

private def multF : Formula 2 0 :=
  disjF (isZeroT (.var 1)) (leT (.var 0) (.val₂ (.var 1)))

private lemma holds_multF {k : ℕ} (v : Fin 2 → ℕ) (V : Fin 0 → Finset ℕ) (hv0 : v 0 = 2 ^ k) :
    multF.holds v V ↔ 2 ^ k ∣ v 1 := by
  simp only [multF, holds_disjF, holds_isZeroT, holds_leT, Term.eval, hv0]
  exact mult_iff

private def nextMultF : Formula 3 0 :=
  .conj (wkFormula ![0, 2] Fin.elim0 multF)
    (.conj (ltT (.var 1) (.var 2))
      (allNat (impF (.conj (ltT (.var 2) (.var 0)) (ltT (.var 0) (.var 3)))
        (.neg (wkFormula ![1, 0] Fin.elim0 multF)))))

private lemma fin_cons_1 {α : Type*} {n : ℕ} (x : α) (v : Fin (n + 1) → α) :
    (Fin.cons x v : Fin (n + 2) → α) 1 = v 0 := rfl
private lemma fin_cons_2 {α : Type*} {n : ℕ} (x : α) (v : Fin (n + 2) → α) :
    (Fin.cons x v : Fin (n + 3) → α) 2 = v 1 := rfl
private lemma fin_cons_3 {α : Type*} {n : ℕ} (x : α) (v : Fin (n + 3) → α) :
    (Fin.cons x v : Fin (n + 4) → α) 3 = v 2 := rfl
private lemma fin_cons_4 {α : Type*} {n : ℕ} (x : α) (v : Fin (n + 4) → α) :
    (Fin.cons x v : Fin (n + 5) → α) 4 = v 3 := rfl
private lemma fin_cons_5 {α : Type*} {n : ℕ} (x : α) (v : Fin (n + 5) → α) :
    (Fin.cons x v : Fin (n + 6) → α) 5 = v 4 := rfl

private lemma holds_nextMultF {k : ℕ} (v : Fin 3 → ℕ) (V : Fin 0 → Finset ℕ)
    (hv0 : v 0 = 2 ^ k) (hv1 : 2 ^ k ∣ v 1) :
    nextMultF.holds v V ↔ v 2 = v 1 + 2 ^ k := by
  simp only [nextMultF, Formula.holds, holds_wkFormula, holds_ltT, holds_allNat, holds_impF,
    Term.eval]
  have h1 : multF.holds (v ∘ ![0, 2]) (V ∘ Fin.elim0) ↔ 2 ^ k ∣ v 2 :=
    holds_multF _ _ (by simp [hv0])
  have h2 : ∀ z, multF.holds (Fin.cons z v ∘ ![1, 0]) (V ∘ Fin.elim0) ↔ 2 ^ k ∣ z :=
    fun z => holds_multF _ _ (by simp [hv0])
  simp only [h1, h2, Fin.cons_zero, fin_cons_2, fin_cons_3, and_imp]
  exact nextMult_iff hv1

-- Variables in `chainF : Formula 3 1`: nat 0 = p, 1 = m, 2 = n; set 0 = A.
private def chainF : Formula 3 1 :=
  .conj (.member (.var 1) 0)
    (.conj (.member (.var 2) 0)
      (.conj
        (allNat (impF (.member (.var 0) 0)
          (.conj (leT (.var 2) (.var 0)) (leT (.var 0) (.var 3)))))
        (allNat (allNat (impF
          (.conj (.member (.var 1) 0)
            (.conj (.member (.var 0) 0)
              (.conj (ltT (.var 1) (.var 0))
                (allNat (impF (.member (.var 0) 0)
                  (.neg (.conj (ltT (.var 2) (.var 0)) (ltT (.var 0) (.var 1)))))))))
          (.conj (.neg (isZeroT (.val₂ (.var 0))))
            (.conj (ltT (.val₂ (.var 0)) (.var 2))
              (.conj (impF (.neg (.equal (.var 1) (.var 3)))
                (ltT (.val₂ (.var 0)) (.val₂ (.var 1))))
                (allNat (impF (.conj (ltT (.var 2) (.var 0)) (ltT (.var 0) (.var 1)))
                  (ltT (.val₂ (.var 0)) (.val₂ (.var 1)))))))))))))

private lemma holds_chainF (v : Fin 3 → ℕ) (V : Fin 1 → Finset ℕ) :
    chainF.holds v V ↔ IsChain (v 0) (v 1) (v 2) (V 0) := by
  simp only [chainF, IsChain, Formula.holds, holds_allNat, holds_impF, holds_leT, holds_ltT,
    holds_isZeroT, Term.eval, Fin.cons_zero, fin_cons_1, fin_cons_2, fin_cons_3,
    Nat.pos_iff_ne_zero, and_imp, ne_eq]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, fun x hx y hy => h4 x y hx hy⟩,
         fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, fun x y hx hy => h4 x hx y hy⟩⟩

-- Variables in `sameOffsetF : Formula 5 0`: nat 0 = p, 1 = m, 2 = n, 3 = m', 4 = n'.
private def sameOffsetF : Formula 5 0 :=
  .exSet (.exSet
    (.conj (wkFormula ![0, 1, 2] ![1] chainF)
      (.conj (wkFormula ![0, 3, 4] ![0] chainF)
        (allNat (iffF
          (.exNat (.conj (.member (.var 0) 1)
            (.conj (.neg (.equal (.var 0) (.var 3))) (.equal (.val₂ (.var 0)) (.var 1)))))
          (.exNat (.conj (.member (.var 0) 0)
            (.conj (.neg (.equal (.var 0) (.var 5))) (.equal (.val₂ (.var 0)) (.var 1))))))))))

private lemma holds_sameOffsetF (v : Fin 5 → ℕ) (V : Fin 0 → Finset ℕ) :
    sameOffsetF.holds v V ↔ SameOffsetPred (v 0) (v 1) (v 2) (v 3) (v 4) := by
  simp only [sameOffsetF, SameOffsetPred, Formula.holds, holds_wkFormula, holds_chainF,
    holds_allNat, holds_iffF, Term.eval, Fin.cons_zero, fin_cons_1, fin_cons_2, fin_cons_3,
    fin_cons_4, fin_cons_5, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, ne_eq]

/-! ### Section 4: `TM0` Tape-Grid Relation and Step Lemmas -/

section TM0Grid

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]

private lemma reaches_iff_seq (M : TM0.Machine Γ Λ) (c₁ c₂ : TM0.Cfg Γ Λ) :
    TM0.Reaches M c₁ c₂ ↔
      ∃ (T : ℕ) (cfg : ℕ → TM0.Cfg Γ Λ),
        cfg 0 = c₁ ∧ cfg T = c₂ ∧ ∀ t < T, TM0.step M (cfg t) = some (cfg (t + 1)) := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, fun _ => c₁, rfl, rfl, fun t ht => by omega⟩
    | @tail b c _ hstep ih =>
      rcases ih with ⟨T, cfg, h0, hT, hsteps⟩
      refine ⟨T + 1, fun t => if t ≤ T then cfg t else c, by simp [h0], by simp, ?_⟩
      intro t ht
      by_cases htT : t < T
      · have h1 : t ≤ T := by omega
        have h2 : t + 1 ≤ T := by omega
        simp only [h1, h2, ↓reduceIte]
        exact hsteps t htT
      · have ht_eq : t = T := by omega
        subst ht_eq
        simp only [le_refl, ↓reduceIte, show ¬ (t + 1 ≤ t) by omega]
        rw [hT]
        exact Option.mem_def.1 hstep
  · rintro ⟨T, cfg, h0, hT, hsteps⟩
    subst h0; subst hT
    induction T with
    | zero => exact Relation.ReflTransGen.refl
    | succ T ih =>
      exact (ih (fun t ht => hsteps t (by omega))).tail
        (Option.mem_def.2 (hsteps T (Nat.lt_succ_self T)))

private lemma tm0_eval_dom_iff (M : TM0.Machine Γ Λ) (l : List Γ) :
    (TM0.eval M l).Dom ↔
      ∃ (T : ℕ) (cfg : ℕ → TM0.Cfg Γ Λ),
        cfg 0 = TM0.init l ∧
        (∀ t < T, TM0.step M (cfg t) = some (cfg (t + 1))) ∧
        TM0.step M (cfg T) = none := by
  unfold TM0.eval
  change (StateTransition.eval (TM0.step M) (TM0.init l)).Dom ↔ _
  rw [Part.dom_iff_mem]
  constructor
  · rintro ⟨c, hmem⟩
    obtain ⟨hreach, hnone⟩ := StateTransition.mem_eval.1 hmem
    obtain ⟨T, cfg, h0, hT, hsteps⟩ := (reaches_iff_seq M _ _).1 hreach
    exact ⟨T, cfg, h0, hsteps, hT ▸ hnone⟩
  · rintro ⟨T, cfg, h0, hsteps, hnone⟩
    have hreach : TM0.Reaches M (TM0.init l) (cfg T) :=
      (reaches_iff_seq M _ _).2 ⟨T, cfg, h0, rfl, hsteps⟩
    exact ⟨cfg T, StateTransition.mem_eval.2 ⟨hreach, hnone⟩⟩

private def TapeRel (p : ℕ) (row : ℕ → Γ) (h : ℕ) (t : Tape Γ) : Prop :=
  h < p ∧
  row h = t.head ∧
  (∀ k : ℕ, if h + 1 + k < p then row (h + 1 + k) = t.right.nth k else t.right.nth k = default) ∧
  (∀ k : ℕ, if k + 1 ≤ h then row (h - (k + 1)) = t.left.nth k else t.left.nth k = default)

private lemma listBlank_nth_mk (l : List Γ) (k : ℕ) :
    (ListBlank.mk l).nth k = l.getD k default := by
  rw [ListBlank.nth_mk, List.getI_eq_getElem?_getD, List.getD_eq_getElem?_getD]

private lemma listBlank_nth_cons (a : Γ) (L : ListBlank Γ) (k : ℕ) :
    (L.cons a).nth k = match k with | 0 => a | k' + 1 => L.nth k' := by
  refine ListBlank.induction_on L fun l => ?_
  cases k with
  | zero => simp [ListBlank.cons_mk]
  | succ k' => simp [ListBlank.cons_mk]

private lemma listBlank_nth_tail (L : ListBlank Γ) (k : ℕ) :
    L.tail.nth k = L.nth (k + 1) := by
  refine ListBlank.induction_on L fun l => ?_
  cases l with
  | nil => simp [ListBlank.tail_mk]
  | cons a as => simp [ListBlank.tail_mk]

private lemma listBlank_head_eq_nth_zero (L : ListBlank Γ) :
    L.head = L.nth 0 := by
  refine ListBlank.induction_on L fun l => ?_
  cases l with
  | nil => simp [ListBlank.head_mk]
  | cons a as => simp [ListBlank.head_mk]

private lemma tapeRel_init {p h₀ : ℕ} {row : ℕ → Γ} {l : List Γ}
    (hh₀ : h₀ < p)
    (hin : ∀ i (hi : i < l.length), h₀ + i < p ∧ row (h₀ + i) = l[i])
    (hout : ∀ c < p, (c < h₀ ∨ h₀ + l.length ≤ c) → row c = default) :
    TapeRel p row h₀ (TM0.init (Λ := Λ) l).Tape := by
  unfold TM0.init Tape.mk₁ Tape.mk₂ Tape.mk'
  cases l with
  | nil =>
    refine ⟨hh₀, ?_, ?_, ?_⟩
    · simp only [ListBlank.head_mk, List.headI_nil]
      exact hout h₀ hh₀ (Or.inr (by simp))
    · intro k
      split_ifs with hlt
      · simp only [ListBlank.tail_mk, List.tail_nil, listBlank_nth_mk, List.getD_nil]
        exact hout (h₀ + 1 + k) hlt (Or.inr (by simp; omega))
      · simp [ListBlank.tail_mk]
    · intro k
      split_ifs with hle
      · simp only [listBlank_nth_mk, List.getD_nil]
        exact hout (h₀ - (k + 1)) (by omega) (Or.inl (by omega))
      · simp
  | cons a r =>
    refine ⟨hh₀, ?_, ?_, ?_⟩
    · simp only [ListBlank.head_mk, List.headI_cons]
      simpa using (hin 0 (Nat.succ_pos _)).2
    · intro k
      simp only [ListBlank.tail_mk, List.tail_cons, listBlank_nth_mk]
      split_ifs with hlt
      · by_cases hk : k < r.length
        · have h1 := (hin (k + 1) (by simp; omega)).2
          have h2 : h₀ + (k + 1) = h₀ + 1 + k := by omega
          rw [h2] at h1
          simp [h1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
        · have hge : h₀ + (a :: r).length ≤ h₀ + 1 + k := by simp; omega
          rw [hout (h₀ + 1 + k) hlt (Or.inr hge)]
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : r.length ≤ k)]
      · have hlen : h₀ + (a :: r).length - 1 < p := by
          have := (hin r.length (by simp)).1
          simp only [List.length_cons]
          omega
        have hk : r.length ≤ k := by simp only [List.length_cons] at hlen; omega
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hk]
    · intro k
      simp only [listBlank_nth_mk, List.getD_nil]
      split_ifs with hle
      · exact hout (h₀ - (k + 1)) (by omega) (Or.inl (by omega))

private lemma tapeRel_write {p h : ℕ} {row row' : ℕ → Γ} {t : Tape Γ} {b : Γ}
    (ht : TapeRel p row h t)
    (hhead : row' h = b)
    (hother : ∀ c < p, c ≠ h → row' c = row c) :
    TapeRel p row' h (t.write b) := by
  rcases ht with ⟨hh, _, hR, hL⟩
  refine ⟨hh, hhead, ?_, ?_⟩
  · intro k
    have hk := hR k
    simp only [Tape.write]
    split_ifs with hlt
    · rw [hother (h + 1 + k) hlt (by omega)]
      simpa [hlt] using hk
    · simpa [hlt] using hk
  · intro k
    have hk := hL k
    simp only [Tape.write]
    split_ifs with hle
    · rw [hother (h - (k + 1)) (by omega) (by omega)]
      simpa [hle] using hk
    · simpa [hle] using hk

private lemma tapeRel_move_right {p h : ℕ} {row row' : ℕ → Γ} {t : Tape Γ}
    (ht : TapeRel p row h t) (hh' : h + 1 < p)
    (hsame : ∀ c < p, row' c = row c) :
    TapeRel p row' (h + 1) (t.move .right) := by
  rcases ht with ⟨hh, hhead, hR, hL⟩
  refine ⟨hh', ?_, ?_, ?_⟩
  · simp only [Tape.move, listBlank_head_eq_nth_zero]
    rw [hsame (h + 1) hh']
    simpa [hh'] using hR 0
  · intro k
    simp only [Tape.move, listBlank_nth_tail]
    have hk := hR (k + 1)
    have heq : h + 1 + 1 + k = h + 1 + (k + 1) := by omega
    rw [heq]
    split_ifs with hlt
    · rw [hsame _ hlt]
      simpa [hlt] using hk
    · simpa [hlt] using hk
  · intro k
    simp only [Tape.move, listBlank_nth_cons]
    cases k with
    | zero =>
      simp only [Nat.add_le_add_iff_right, Nat.zero_le, ↓reduceIte, Nat.add_sub_cancel]
      rw [hsame h hh, hhead]
    | succ k' =>
      have hk := hL k'
      have heq1 : k' + 1 + 1 ≤ h + 1 ↔ k' + 1 ≤ h := by omega
      have heq2 : h + 1 - (k' + 1 + 1) = h - (k' + 1) := by omega
      split_ifs with hle
      · have hle' : k' + 1 ≤ h := heq1.1 hle
        rw [heq2, hsame _ (by omega)]
        simpa [hle'] using hk
      · have hle' : ¬ (k' + 1 ≤ h) := fun hc => hle (heq1.2 hc)
        simpa [hle'] using hk

private lemma tapeRel_move_left {p h : ℕ} {row row' : ℕ → Γ} {t : Tape Γ}
    (ht : TapeRel p row h t) (hh_pos : 0 < h)
    (hsame : ∀ c < p, row' c = row c) :
    TapeRel p row' (h - 1) (t.move .left) := by
  rcases ht with ⟨hh, hhead, hR, hL⟩
  refine ⟨by omega, ?_, ?_, ?_⟩
  · simp only [Tape.move, listBlank_head_eq_nth_zero]
    rw [hsame (h - 1) (by omega)]
    simpa [Nat.succ_le_of_lt hh_pos] using hL 0
  · intro k
    simp only [Tape.move, listBlank_nth_cons]
    cases k with
    | zero =>
      have heq : h - 1 + 1 + 0 = h := by omega
      rw [heq]
      simp only [hh, ↓reduceIte]
      rw [hsame h hh, hhead]
    | succ k' =>
      have hk := hR k'
      have heq : h - 1 + 1 + (k' + 1) = h + 1 + k' := by omega
      rw [heq]
      split_ifs with hlt
      · rw [hsame _ hlt]
        simpa [hlt] using hk
      · simpa [hlt] using hk
  · intro k
    simp only [Tape.move, listBlank_nth_tail]
    have hk := hL (k + 1)
    have heq1 : k + 1 ≤ h - 1 ↔ k + 1 + 1 ≤ h := by omega
    have heq2 : h - 1 - (k + 1) = h - (k + 1 + 1) := by omega
    split_ifs with hle
    · have hle' : k + 1 + 1 ≤ h := heq1.1 hle
      rw [heq2, hsame _ (by omega)]
      simpa [hle'] using hk
    · have hle' : ¬ (k + 1 + 1 ≤ h) := fun hc => hle (heq1.2 hc)
      simpa [hle'] using hk

end TM0Grid

/-! ### Section 5: `WS1S + V₂` Halting Formula and Equivalence with `TM0` Halting -/

section GridFormula

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]

private def symVar (G L : ℕ) (g : Fin G) : Fin (G + L) := Fin.castAdd L g
private def stateVar (G L : ℕ) (q : Fin L) : Fin (G + L) := Fin.natAdd G q

-- Base context has 4 nat vars: 0 = p, 1 = mEnd, 2 = mLim, 3 = h₀; and G + L set vars.
private def geomF (G L : ℕ) : Formula 4 (G + L) :=
  .conj (wkFormula ![0] Fin.elim0 pow2F)
    (.conj (wkFormula ![0, 1] Fin.elim0 multF)
      (.conj (wkFormula ![0, 1, 2] Fin.elim0 nextMultF)
        (.conj (.neg (isZeroT (.var 3))) (ltT (.succ (.var 3)) (.var 0)))))

private def uniqueSymF (G L : ℕ) : Formula 4 (G + L) :=
  allNat (impF (ltT (.var 0) (.var 3))
    (.conj
      (bigDisj ((List.finRange G).map fun g => .member (.var 0) (symVar G L g)))
      (bigConj ((List.finRange G).flatMap fun g₁ =>
        ((List.finRange G).filter (· ≠ g₁)).map fun g₂ =>
          .neg (.conj (.member (.var 0) (symVar G L g₁)) (.member (.var 0) (symVar G L g₂)))))))

private def initHeadF (G L : ℕ) (dΛ : Fin L) : Formula 4 (G + L) :=
  .conj (.member (.var 3) (stateVar G L dΛ))
    (.conj
      (bigConj (((List.finRange L).filter (· ≠ dΛ)).map fun q =>
        .neg (.member (.var 3) (stateVar G L q))))
      (allNat (impF (.conj (ltT (.var 0) (.var 1)) (.neg (.equal (.var 0) (.var 4))))
        (bigConj ((List.finRange L).map fun q =>
          .neg (.member (.var 0) (stateVar G L q)))))))

private def inputCellsRevF (G L : ℕ) : List (Fin G) → Formula 4 (G + L)
  | [] => trueF
  | g :: gs =>
      .conj (inputCellsRevF G L gs)
        (.conj (ltT (iterSucc gs.length (.var 3)) (.var 0))
          (.member (iterSucc gs.length (.var 3)) (symVar G L g)))

private def outsideDefaultF (G L : ℕ) (dΓ : Fin G) (len : ℕ) : Formula 4 (G + L) :=
  allNat (impF (ltT (.var 0) (.var 1))
    (impF (disjF (ltT (.var 0) (.var 4)) (leT (iterSucc len (.var 4)) (.var 0)))
      (.member (.var 0) (symVar G L dΓ))))

private def initRowF (G L : ℕ) (dΓ : Fin G) (dΛ : Fin L) (r : List (Fin G)) : Formula 4 (G + L) :=
  .conj (initHeadF G L dΛ) (.conj (inputCellsRevF G L r) (outsideDefaultF G L dΓ r.length))

-- Inside `transF`, we bind `m`, `m'`, `m''`, `h` on top of the 4 base nat vars:
-- After `allNat` (m), `allNat` (m'), `allNat` (m''):
--   0 = m'', 1 = m', 2 = m, 3 = p, 4 = mEnd, 5 = mLim, 6 = h₀.
-- Inside `allNat` (h):
--   0 = h, 1 = m'', 2 = m', 3 = m, 4 = p, 5 = mEnd, 6 = mLim, 7 = h₀.
-- Inside `allNat` (h'):
--   0 = h', 1 = h, 2 = m'', 3 = m', 4 = m, 5 = p, 6 = mEnd, 7 = mLim, 8 = h₀.

private def noOtherHeadF {n : ℕ} (G L : ℕ) (m'Var m''Var : Fin n) (target : Term (n + 1)) :
    Formula n (G + L) :=
  allNat (impF
    (.conj (leT (.var m'Var.succ) (.var 0))
      (.conj (ltT (.var 0) (.var m''Var.succ))
        (.neg (.equal (.var 0) target))))
    (bigConj ((List.finRange L).map fun q => .neg (.member (.var 0) (stateVar G L q)))))

private def onlyStateAtF {n : ℕ} (G L : ℕ) (t : Term n) (q' : Fin L) : Formula n (G + L) :=
  .conj (.member t (stateVar G L q'))
    (bigConj (((List.finRange L).filter (· ≠ q')).map fun q₂ =>
      .neg (.member t (stateVar G L q₂))))

private def copyTapeAllF (G L : ℕ) : Formula 9 (G + L) :=
  -- 0 = h', 1 = h, 2 = m'', 3 = m', 4 = m, 5 = p; after x (1) and x' (0):
  -- x' = 0, x = 1, h' = 2, h = 3, m'' = 4, m' = 5, m = 6, p = 7
  allNat (allNat (impF (wkFormula ![7, 6, 1, 5, 0] Fin.elim0 sameOffsetF)
    (bigConj ((List.finRange G).map fun g =>
      iffF (.member (.var 1) (symVar G L g)) (.member (.var 0) (symVar G L g))))))

private def copyTapeExceptHeadF (G L : ℕ) : Formula 9 (G + L) :=
  allNat (allNat (impF
    (.conj (wkFormula ![7, 6, 1, 5, 0] Fin.elim0 sameOffsetF) (.neg (.equal (.var 1) (.var 3))))
    (bigConj ((List.finRange G).map fun g =>
      iffF (.member (.var 1) (symVar G L g)) (.member (.var 0) (symVar G L g))))))

private def stepRuleF (eΓ : Γ ≃ Fin G) (eΛ : Λ ≃ Fin L) (M : TM0.Machine Γ Λ)
    (q : Fin L) (a : Fin G) : Formula 8 (G + L) :=
  match M (eΛ.symm q) (eΓ.symm a) with
  | none => falseF
  | some (q', .write b) =>
      allNat (impF (wkFormula ![5, 4, 1, 3, 0] Fin.elim0 sameOffsetF)
        (.conj (onlyStateAtF G L (.var 0) (eΛ q'))
          (.conj (.member (.var 0) (symVar G L (eΓ b)))
            (.conj (noOtherHeadF G L 3 2 (.var 1))
              (copyTapeExceptHeadF G L)))))
  | some (q', .move .right) =>
      allNat (impF (wkFormula ![5, 4, 1, 3, 0] Fin.elim0 sameOffsetF)
        (.conj (onlyStateAtF G L (.succ (.var 0)) (eΛ q'))
          (.conj (noOtherHeadF G L 3 2 (.succ (.var 1)))
            (copyTapeAllF G L))))
  | some (q', .move .left) =>
      allNat (impF (wkFormula ![5, 4, 1, 3, 0] Fin.elim0 sameOffsetF)
        (allNat (impF (.equal (.succ (.var 0)) (.var 1))
          (.conj (onlyStateAtF G L (.var 0) (eΛ q'))
            (.conj (noOtherHeadF G L 4 3 (.var 1))
              (wkFormula Fin.succ id (copyTapeAllF G L)))))))

private def transF (eΓ : Γ ≃ Fin G) (eΛ : Λ ≃ Fin L) (M : TM0.Machine Γ Λ) :
    Formula 4 (G + L) :=
  -- bind m (0), m' (0), m'' (0)
  allNat (impF (.conj (wkFormula ![1, 0] Fin.elim0 multF) (ltT (.var 0) (.var 2)))
    (allNat (impF (wkFormula ![2, 1, 0] Fin.elim0 nextMultF)
      (allNat (impF (wkFormula ![3, 1, 0] Fin.elim0 nextMultF)
        (.conj
          (.exNat (.conj (ltT (.var 3) (.var 0))
            (.conj (ltT (.succ (.var 0)) (.var 2))
              (bigDisj ((List.finRange L).map fun q => .member (.var 0) (stateVar G L q))))))
          (allNat (impF (.conj (ltT (.var 3) (.var 0)) (ltT (.succ (.var 0)) (.var 2)))
            (bigConj ((List.finRange L).flatMap fun q =>
              (List.finRange G).map fun a =>
                impF (.conj (.member (.var 0) (stateVar G L q))
                            (.member (.var 0) (symVar G L a)))
                  (stepRuleF eΓ eΛ M q a)))))))))))

private def haltRowF (eΓ : Γ ≃ Fin G) (eΛ : Λ ≃ Fin L) (M : TM0.Machine Γ Λ) :
    Formula 4 (G + L) :=
  .exNat (.conj (leT (.var 2) (.var 0))
    (.conj (ltT (.var 0) (.var 3))
      (bigDisj ((List.finRange L).flatMap fun q =>
        ((List.finRange G).filter fun a => (M (eΛ.symm q) (eΓ.symm a)).isNone).map fun a =>
          .conj (.member (.var 0) (stateVar G L q)) (.member (.var 0) (symVar G L a))))))

private def fixedRestF (eΓ : Γ ≃ Fin G) (eΛ : Λ ≃ Fin L) (M : TM0.Machine Γ Λ) :
    Formula 4 (G + L) :=
  .conj (geomF G L) (.conj (uniqueSymF G L) (.conj (transF eΓ eΛ M) (haltRowF eΓ eΛ M)))

private def haltingFormula (eΓ : Γ ≃ Fin G) (eΛ : Λ ≃ Fin L) (M : TM0.Machine Γ Λ)
    (l : List (Fin G)) : Formula 0 0 :=
  exNats (exSets (.conj (initRowF G L (eΓ default) (eΛ default) l.reverse)
                        (fixedRestF eΓ eΛ M)))

/-! #### Semantics of Each Subformula -/

private lemma holds_inputCellsRevF (G L : ℕ) (r : List (Fin G))
    (v : Fin 4 → ℕ) (V : Fin (G + L) → Finset ℕ) :
    (inputCellsRevF G L r).holds v V ↔
      ∀ i (hi : i < r.length),
        v 3 + i < v 0 ∧ v 3 + i ∈ V (symVar G L (r.reverse[i]'(by simpa))) := by
  induction r with
  | nil => simp [inputCellsRevF, holds_trueF]
  | cons g gs ih =>
    simp only [inputCellsRevF, Formula.holds, holds_ltT, eval_iterSucc, Term.eval, ih]
    constructor
    · rintro ⟨hgs, hlt, hmem⟩ i hi
      simp only [List.length_cons] at hi
      by_cases h : i < gs.length
      · have := hgs i h
        have hidx : (g :: gs).reverse[i]'(by simp; omega) = gs.reverse[i]'(by simpa) := by
          simp only [List.reverse_cons]
          rw [List.getElem_append_left (by simpa using h)]
        rw [hidx]; exact this
      · have hi_eq : i = gs.length := by omega
        subst hi_eq
        have hidx : (g :: gs).reverse[gs.length]'(by simp) = g := by
          simp only [List.reverse_cons]
          rw [List.getElem_append_right (by simp)]
          simp
        rw [hidx]; exact And.intro hlt hmem
    · intro hall
      refine ⟨fun i hi => ?_, ?_, ?_⟩
      · have := hall i (by simp; omega)
        have hidx : (g :: gs).reverse[i]'(by simp; omega) = gs.reverse[i]'(by simpa) := by
          simp only [List.reverse_cons]
          rw [List.getElem_append_left (by simpa using hi)]
        rw [← hidx]; exact this
      · exact (hall gs.length (by simp)).1
      · have := (hall gs.length (by simp)).2
        have hidx : (g :: gs).reverse[gs.length]'(by simp) = g := by
          simp only [List.reverse_cons]
          rw [List.getElem_append_right (by simp)]
          simp
        rw [← hidx]; exact this

private lemma holds_onlyStateAtF {n : ℕ} (G L : ℕ) (t : Term n) (q' : Fin L)
    (v : Fin n → ℕ) (V : Fin (G + L) → Finset ℕ) :
    (onlyStateAtF G L t q').holds v V ↔
      ∀ q₂ : Fin L, t.eval v ∈ V (stateVar G L q₂) ↔ q₂ = q' := by
  simp only [onlyStateAtF, Formula.holds, holds_bigConj, List.mem_map, List.mem_filter,
    List.mem_finRange, true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨hq', hne⟩ q₂
    constructor
    · intro hmem
      by_contra h
      exact hne _ ⟨q₂, h, rfl⟩ hmem
    · rintro rfl
      exact hq'
  · intro hall
    exact ⟨(hall q').2 rfl, fun _ ⟨q₂, hne, hEq⟩ => hEq ▸ fun hm => hne ((hall q₂).1 hm)⟩

private lemma holds_noOtherHeadF {n : ℕ} (G L : ℕ) (m'Var m''Var : Fin n) (target : Term (n + 1))
    (v : Fin n → ℕ) (V : Fin (G + L) → Finset ℕ) :
    (noOtherHeadF G L m'Var m''Var target).holds v V ↔
      ∀ x', v m'Var ≤ x' → x' < v m''Var → x' ≠ target.eval (Fin.cons x' v) →
        ∀ q₂ : Fin L, x' ∉ V (stateVar G L q₂) := by
  simp only [noOtherHeadF, holds_allNat, holds_impF, Formula.holds, holds_leT, holds_ltT,
    holds_bigConj, List.mem_map, List.mem_finRange, true_and, Term.eval, Fin.cons_zero,
    Fin.cons_succ]
  constructor
  · intro h x' h1 h2 hne q₂
    exact h x' ⟨h1, h2, hne⟩ _ ⟨q₂, rfl⟩
  · rintro h x' ⟨h1, h2, hne⟩ _ ⟨q₂, rfl⟩
    exact h x' h1 h2 hne q₂

/-! #### Soundness & Completeness of `haltingFormula` -/

private lemma haltingFormula_sound (eΓ : Γ ≃ Fin G) (eΛ : Λ ≃ Fin L) (M : TM0.Machine Γ Λ)
    (l : List Γ)
    (h : (haltingFormula eΓ eΛ M (l.map eΓ)).holds Fin.elim0 Fin.elim0) :
    (TM0.eval M l).Dom := by
  rw [haltingFormula, holds_exNats] at h
  rcases h with ⟨v, hv⟩
  rw [holds_exSets] at hv
  rcases hv with ⟨V, hinit, hgeom, huniq, htrans, hhalt⟩
  -- Unpack geometry
  simp only [geomF, Formula.holds, holds_wkFormula, holds_pow2F, holds_isZeroT, holds_ltT,
    Term.eval, Function.comp_apply, Matrix.cons_val_zero
    ] at hgeom
  rcases hgeom with ⟨⟨k, hk⟩, hmult_mEnd, hnext_mLim, hh₀_ne0, hh₀_lt⟩
  have hmEnd_dvd : 2 ^ k ∣ v 1 := (holds_multF _ _ (by simp [hk])).1 hmult_mEnd
  have hmLim_eq : v 2 = v 1 + 2 ^ k := (holds_nextMultF _ _ (by simp [hk]) hmEnd_dvd).1 hnext_mLim
  set p := v 0
  set mEnd := v 1
  set mLim := v 2
  set h₀ := v 3
  obtain ⟨T, hT⟩ := hmEnd_dvd
  have hT_eq : mEnd = T * p := by rw [hT, hk, mul_comm]
  have hmLim_T : mLim = (T + 1) * p := by rw [hmLim_eq, hT_eq, hk]; ring
  have hp_pos : 0 < p := by rw [hk]; positivity
  have hlt_lim_row : ∀ r ≤ T, ∀ c < p, r * p + c < mLim := fun r hr c hc => by
    rw [hmLim_T]
    calc r * p + c < r * p + p := Nat.add_lt_add_left hc _
      _ = (r + 1) * p := by ring
      _ ≤ (T + 1) * p := Nat.mul_le_mul_right p (by omega)
  -- Unpack unique tape symbols on [0, mLim)
  have huniq' : ∀ x < mLim, ∃! g : Fin G, x ∈ V (symVar G L g) := by
    intro x hx
    simp only [uniqueSymF, holds_allNat, holds_impF, holds_ltT, Formula.holds, holds_bigDisj,
      holds_bigConj, List.mem_map, List.mem_flatMap, List.mem_filter, List.mem_finRange,
      true_and, decide_eq_true_eq, Term.eval, Fin.cons_zero, fin_cons_3] at huniq
    obtain ⟨⟨_, ⟨g, rfl⟩, hg⟩, hdisj⟩ := huniq x hx
    refine ⟨g, hg, fun g' hg' => ?_⟩
    by_contra hne
    exact hdisj _ ⟨g', ⟨g, Ne.symm hne, rfl⟩⟩ ⟨hg', hg⟩
  classical
  let cellSym : ℕ → Γ := fun x =>
    if hx : x < mLim then eΓ.symm (Classical.choose (huniq' x hx)) else default
  have cellSym_iff : ∀ x (hx : x < mLim) (g : Fin G),
      x ∈ V (symVar G L g) ↔ cellSym x = eΓ.symm g := by
    intro x hx g
    have hspec := Classical.choose_spec (huniq' x hx)
    simp only [cellSym, dif_pos hx]
    constructor
    · intro hmem
      rw [hspec.2 g hmem]
    · intro heq
      have hg : Classical.choose (huniq' x hx) = g := eΓ.symm.injective heq
      rw [← hg]
      exact hspec.1
  -- Main induction on rows t ≤ T
  have hrow : ∀ t ≤ T, ∃ (cfg : TM0.Cfg Γ Λ) (col : ℕ),
      TM0.Reaches M (TM0.init l) cfg ∧
      TapeRel p (fun c => cellSym (t * p + c)) col cfg.Tape ∧
      (∀ c < p, ∀ q : Fin L, t * p + c ∈ V (stateVar G L q) ↔ c = col ∧ q = eΛ cfg.q) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨TM0.init l, h₀, Relation.ReflTransGen.refl, ?_, ?_⟩
      · rcases hinit with ⟨_, hcells, hout⟩
        rw [holds_inputCellsRevF] at hcells
        have hin : ∀ i (hi : i < l.length), h₀ + i < p ∧ cellSym (0 * p + (h₀ + i)) = l[i] := by
          intro i hi
          have hi' : i < (l.map eΓ).reverse.length := by simp [hi]
          obtain ⟨hlt, hmem⟩ := hcells i hi'
          have hltLim : h₀ + i < mLim := by
            simpa using hlt_lim_row 0 (Nat.zero_le T) (h₀ + i) hlt
          have hrev : (l.map eΓ).reverse.reverse[i]'(by simpa using hi') = eΓ l[i] := by
            simp
          rw [hrev] at hmem
          have hsym := (cellSym_iff (h₀ + i) hltLim (eΓ l[i])).1 hmem
          simpa using And.intro hlt hsym
        have hout' : ∀ c < p, (c < h₀ ∨ h₀ + l.length ≤ c) → cellSym (0 * p + c) = default := by
          intro c hc hcond
          simp only [outsideDefaultF, holds_allNat, holds_impF, holds_ltT, holds_disjF, holds_leT,
            eval_iterSucc, Formula.holds, Term.eval, Fin.cons_zero, fin_cons_1, fin_cons_4, 
            List.length_reverse, List.length_map] at hout
          have hmem := hout c hc hcond
          have hcLim : c < mLim := by simpa using hlt_lim_row 0 (Nat.zero_le T) c hc
          have hsym := (cellSym_iff c hcLim (eΓ default)).1 hmem
          simpa using hsym
        exact tapeRel_init (by omega) hin hout'
      · rcases hinit with ⟨hhead0, _, _⟩
        simp only [initHeadF, Formula.holds, holds_bigConj, holds_allNat, holds_impF, holds_ltT,
          List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
          Term.eval, Fin.cons_zero, fin_cons_1, fin_cons_4] at hhead0
        rcases hhead0 with ⟨hh₀_in, hh₀_uniq, hother0⟩
        intro c hc q
        simp only [Nat.zero_mul, zero_add, TM0.init]
        constructor
        · intro hmem
          by_cases hch : c = h₀
          · subst hch
            refine ⟨rfl, ?_⟩
            by_contra hne
            exact hh₀_uniq _ ⟨q, hne, rfl⟩ hmem
          · exact absurd hmem (hother0 c ⟨hc, hch⟩ _ ⟨q, rfl⟩)
        · rintro ⟨rfl, rfl⟩
          exact hh₀_in
    | succ t ih =>
      intro ht1
      obtain ⟨cfg, col, hreach, htape, hstate⟩ := ih (by omega)
      -- Instantiate `transF` at m = t * p, m' = (t + 1) * p, m'' = (t + 2) * p
      set m := t * p
      set m' := (t + 1) * p
      set m'' := (t + 2) * p
      have hm_dvd : 2 ^ k ∣ m := ⟨t, by rw [← hk, mul_comm]⟩
      have hm'_dvd : 2 ^ k ∣ m' := ⟨t + 1, by rw [← hk, mul_comm]⟩
      have hm_lt : m < mEnd := by
        rw [hT_eq]
        exact Nat.mul_lt_mul_of_pos_right (by omega) hp_pos
      have hm'_eq : m' = m + 2 ^ k := by rw [← hk]; ring
      have hm''_eq : m'' = m' + 2 ^ k := by rw [← hk]; ring
      simp only [transF, holds_allNat, holds_impF, Formula.holds, holds_wkFormula, holds_ltT,
        Term.eval, Fin.cons_zero, fin_cons_1, fin_cons_2, fin_cons_3] at htrans
      have hmult_m : multF.holds (Fin.cons m v ∘ ![1, 0]) (V ∘ Fin.elim0) :=
        (holds_multF _ _ (by exact hk)).2 hm_dvd
      have hnext_m' : nextMultF.holds (Fin.cons m' (Fin.cons m v) ∘ ![2, 1, 0]) (V ∘ Fin.elim0) :=
        (holds_nextMultF _ _ (by exact hk) hm_dvd).2 hm'_eq
      have hnext_m'' :
          nextMultF.holds (Fin.cons m'' (Fin.cons m' (Fin.cons m v)) ∘ ![3, 1, 0]) (V ∘ Fin.elim0) :=
        (holds_nextMultF _ _ (by exact hk) hm'_dvd).2 hm''_eq
      obtain ⟨hex_head, hall_step⟩ := htrans m ⟨hmult_m, hm_lt⟩ m' hnext_m' m'' hnext_m''
      -- Row m has an interior head, which by IH must be m + col!
      simp only [holds_bigDisj, List.mem_map, List.mem_finRange,
        true_and] at hex_head
      rcases hex_head with ⟨h, hm_lt_h, h_succ_lt, _, ⟨q_ex, rfl⟩, h_in_q⟩
      have hcol_sub : h - m < p := by omega
      have h_eq_mc : h = m + (h - m) := by omega
      have hst := (hstate (h - m) hcol_sub q_ex).1 (h_eq_mc ▸ h_in_q)
      have hcol_eq : h - m = col := hst.1
      have hh_eq : h = m + col := by omega
      have hcol_pos : 0 < col := by omega
      have hcol_succ : col + 1 < p := by omega
      -- Now apply `hall_step` at h = m + col, q = eΛ cfg.q, a = eΓ cfg.Tape.head
      set q := eΛ cfg.q
      set a := eΓ cfg.Tape.head
      have hh_in_state : h ∈ V (stateVar G L q) := by
        rw [hh_eq]; exact (hstate col htape.1 q).2 ⟨rfl, rfl⟩
      have hh_lt_lim : h < mLim := by rw [hh_eq]; exact hlt_lim_row t (by omega) col htape.1
      have hh_in_sym : h ∈ V (symVar G L a) := by
        have htape_head : cellSym (m + col) = cfg.Tape.head := htape.2.1
        rw [cellSym_iff h hh_lt_lim a, hh_eq, htape_head, eΓ.symm_apply_apply]
      have hstep_qa : (stepRuleF eΓ eΛ M q a).holds
          (Fin.cons h (Fin.cons m'' (Fin.cons m' (Fin.cons m v)))) V := by
        have hall_h := hall_step h ⟨hm_lt_h, h_succ_lt⟩
        rw [holds_bigConj] at hall_h
        have hmem_qa : impF (.conj (.member (.var 0) (stateVar G L q))
            (.member (.var 0) (symVar G L a))) (stepRuleF eΓ eΛ M q a) ∈
            ((List.finRange L).flatMap fun q₁ =>
              (List.finRange G).map fun a₁ =>
                impF (.conj (.member (.var 0) (stateVar G L q₁))
                            (.member (.var 0) (symVar G L a₁)))
                  (stepRuleF eΓ eΛ M q₁ a₁)) := by
          simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
          exact ⟨q, a, rfl⟩
        have himp := hall_h _ hmem_qa
        rw [holds_impF] at himp
        exact himp ⟨hh_in_state, hh_in_sym⟩
      -- Helper: SameOffset holds for (m + c, m' + c) when c < p
      have hsame_c : ∀ c < p, SameOffsetPred (2 ^ k) m (m + c) m' (m' + c) := by
        intro c hc
        rw [sameOffsetPred_iff hm_dvd hm'_dvd]
        refine ⟨by omega, by rw [← hk]; omega, by omega, by rw [← hk]; omega, by omega⟩
      -- Case split on M cfg.q cfg.Tape.head
      have hq_symm : eΛ.symm q = cfg.q := eΛ.symm_apply_apply cfg.q
      have ha_symm : eΓ.symm a = cfg.Tape.head := eΓ.symm_apply_apply cfg.Tape.head
      unfold stepRuleF at hstep_qa
      rw [hq_symm, ha_symm] at hstep_qa
      cases hM : M cfg.q cfg.Tape.head with
      | none =>
        rw [hM, holds_falseF] at hstep_qa
        exact hstep_qa.elim
      | some act =>
        rcases act with ⟨q', stmt⟩
        rw [hM] at hstep_qa
        cases stmt with
        | write b =>
          have hreach' : TM0.Reaches M (TM0.init l) ⟨q', cfg.Tape.write b⟩ :=
            hreach.tail (Option.mem_def.2 (by simp [TM0.step, hM]))
          dsimp only at hstep_qa
          simp only [holds_allNat, holds_impF, holds_wkFormula, holds_sameOffsetF, Formula.holds,
            holds_onlyStateAtF, holds_noOtherHeadF, Term.eval, Fin.cons_zero, fin_cons_1, fin_cons_2, fin_cons_3] at hstep_qa
          have hso_h : SameOffsetPred (v 0) m h m' (m' + col) := by
            rw [show v 0 = 2 ^ k from hk, hh_eq]; exact hsame_c col htape.1
          obtain ⟨honly, hwrite_b, hno_other, hcopy⟩ := hstep_qa (m' + col) hso_h
          have hm'_col_lim : m' + col < mLim := hlt_lim_row (t + 1) ht1 col htape.1
          have hcell_b : cellSym (m' + col) = b := by
            have := (cellSym_iff (m' + col) hm'_col_lim (eΓ b)).1 hwrite_b
            simpa using this
          have hcell_other : ∀ c < p, c ≠ col → cellSym (m' + c) = cellSym (m + c) := by
            intro c hc hne
            simp only [copyTapeExceptHeadF, holds_allNat, holds_impF, Formula.holds,
              holds_wkFormula, holds_sameOffsetF, holds_bigConj, List.mem_map,
              List.mem_finRange, true_and, Term.eval, Fin.cons_zero, fin_cons_1, fin_cons_2, fin_cons_3] at hcopy
            have hso_c : SameOffsetPred (v 0) m (m + c) m' (m' + c) := by
              rw [show v 0 = 2 ^ k from hk]; exact hsame_c c hc
            have hne_h : m + c ≠ h := by omega
            have hiff := hcopy (m + c) (m' + c) ⟨hso_c, hne_h⟩ _ ⟨eΓ (cellSym (m + c)), rfl⟩
            simp only [holds_iffF, Formula.holds, Term.eval, Fin.cons_zero, fin_cons_1] at hiff
            have hmc_lim : m + c < mLim := hlt_lim_row t (by omega) c hc
            have hm'c_lim : m' + c < mLim := hlt_lim_row (t + 1) ht1 c hc
            have hin_m : m + c ∈ V (symVar G L (eΓ (cellSym (m + c)))) := by
              rw [cellSym_iff (m + c) hmc_lim, eΓ.symm_apply_apply]
            have hin_m' := hiff.1 hin_m
            have hsym := (cellSym_iff (m' + c) hm'c_lim (eΓ (cellSym (m + c)))).1 hin_m'
            simpa using hsym
          refine ⟨⟨q', cfg.Tape.write b⟩, col, hreach',
            tapeRel_write htape hcell_b hcell_other, ?_⟩
          intro c hc q₂
          by_cases hcc : c = col
          · subst hcc
            simpa using honly q₂
          · constructor
            · intro hmem
              exact absurd hmem (hno_other (m' + c) (by omega) (by omega) (by omega) q₂)
            · rintro ⟨rfl, _⟩
              exact (hcc rfl).elim
        | move dir =>
          cases dir with
          | right =>
            have hreach' : TM0.Reaches M (TM0.init l) ⟨q', cfg.Tape.move .right⟩ :=
              hreach.tail (Option.mem_def.2 (by simp [TM0.step, hM]))
            dsimp only at hstep_qa
            simp only [holds_allNat, holds_impF, holds_wkFormula, holds_sameOffsetF, Formula.holds,
              holds_onlyStateAtF, holds_noOtherHeadF, Term.eval, Fin.cons_zero, fin_cons_1, fin_cons_2, fin_cons_3] at hstep_qa
            have hso_h : SameOffsetPred (v 0) m h m' (m' + col) := by
              rw [show v 0 = 2 ^ k from hk, hh_eq]; exact hsame_c col htape.1
            obtain ⟨honly, hno_other, hcopy⟩ := hstep_qa (m' + col) hso_h
            have hcell_all : ∀ c < p, cellSym (m' + c) = cellSym (m + c) := by
              intro c hc
              simp only [copyTapeAllF, holds_allNat, holds_impF, holds_wkFormula,
                holds_sameOffsetF, holds_bigConj, List.mem_map, List.mem_finRange,
                true_and] at hcopy
              have hso_c : SameOffsetPred (v 0) m (m + c) m' (m' + c) := by
                rw [show v 0 = 2 ^ k from hk]; exact hsame_c c hc
              have hiff := hcopy (m + c) (m' + c) hso_c _ ⟨eΓ (cellSym (m + c)), rfl⟩
              simp only [holds_iffF, Formula.holds, Term.eval, Fin.cons_zero, fin_cons_1] at hiff
              have hmc_lim : m + c < mLim := hlt_lim_row t (by omega) c hc
              have hm'c_lim : m' + c < mLim := hlt_lim_row (t + 1) ht1 c hc
              have hin_m : m + c ∈ V (symVar G L (eΓ (cellSym (m + c)))) := by
                rw [cellSym_iff (m + c) hmc_lim, eΓ.symm_apply_apply]
              have hsym := (cellSym_iff (m' + c) hm'c_lim (eΓ (cellSym (m + c)))).1 (hiff.1 hin_m)
              simpa using hsym
            refine ⟨⟨q', cfg.Tape.move .right⟩, col + 1, hreach',
              tapeRel_move_right htape hcol_succ hcell_all, ?_⟩
            intro c hc q₂
            by_cases hcc : c = col + 1
            · subst hcc
              have heq' : m' + (col + 1) = (m' + col).succ := by omega
              rw [heq']
              simpa using honly q₂
            · constructor
              · intro hmem
                exact absurd hmem (hno_other (m' + c) (by omega) (by omega) (by omega) q₂)
              · rintro ⟨rfl, _⟩
                exact (hcc rfl).elim
          | left =>
            have hreach' : TM0.Reaches M (TM0.init l) ⟨q', cfg.Tape.move .left⟩ :=
              hreach.tail (Option.mem_def.2 (by simp [TM0.step, hM]))
            dsimp only at hstep_qa
            simp only [holds_allNat, holds_impF, holds_wkFormula, holds_sameOffsetF, Formula.holds,
              holds_onlyStateAtF, holds_noOtherHeadF, Term.eval, Fin.cons_zero, fin_cons_1, fin_cons_2, fin_cons_3, fin_cons_4] at hstep_qa
            have hso_h : SameOffsetPred (v 0) m h m' (m' + col) := by
              rw [show v 0 = 2 ^ k from hk, hh_eq]; exact hsame_c col htape.1
            have hL_succ : (m' + (col - 1)).succ = m' + col := by omega
            obtain ⟨honly, hno_other, hcopy⟩ := hstep_qa (m' + col) hso_h (m' + (col - 1)) hL_succ
            have hcell_all : ∀ c < p, cellSym (m' + c) = cellSym (m + c) := by
              intro c hc
              simp only [copyTapeAllF, holds_allNat, holds_impF, holds_wkFormula,
                holds_sameOffsetF, holds_bigConj, List.mem_map, List.mem_finRange,
                true_and, Function.comp_apply] at hcopy
              have hso_c : SameOffsetPred (v 0) m (m + c) m' (m' + c) := by
                rw [show v 0 = 2 ^ k from hk]; exact hsame_c c hc
              have hiff := hcopy (m + c) (m' + c) hso_c _ ⟨eΓ (cellSym (m + c)), rfl⟩
              simp only [holds_iffF, Formula.holds, Term.eval, Fin.cons_zero, fin_cons_1] at hiff
              have hmc_lim : m + c < mLim := hlt_lim_row t (by omega) c hc
              have hm'c_lim : m' + c < mLim := hlt_lim_row (t + 1) ht1 c hc
              have hin_m : m + c ∈ V (symVar G L (eΓ (cellSym (m + c)))) := by
                rw [cellSym_iff (m + c) hmc_lim, eΓ.symm_apply_apply]
              have hsym := (cellSym_iff (m' + c) hm'c_lim (eΓ (cellSym (m + c)))).1 (hiff.1 hin_m)
              simpa using hsym
            refine ⟨⟨q', cfg.Tape.move .left⟩, col - 1, hreach',
              tapeRel_move_left htape hcol_pos hcell_all, ?_⟩
            intro c hc q₂
            by_cases hcc : c = col - 1
            · subst hcc
              simpa using honly q₂
            · constructor
              · intro hmem
                exact absurd hmem (hno_other (m' + c) (by omega) (by omega) (by omega) q₂)
              · rintro ⟨rfl, _⟩
                exact (hcc rfl).elim
  -- Apply `hrow T` and `hhalt`
  obtain ⟨cfgT, colT, hreachT, htapeT, hstateT⟩ := hrow T (le_refl T)
  simp only [haltRowF, Formula.holds, holds_leT, holds_ltT, holds_bigDisj, List.mem_flatMap,
    List.mem_map, List.mem_filter, List.mem_finRange, true_and, Term.eval,
    Fin.cons_zero, fin_cons_2, fin_cons_3] at hhalt
  rcases hhalt with ⟨h, hmEnd_le, hh_lt, _, ⟨q, a, hnone_qa, rfl⟩, h_in_q, h_in_a⟩
  have hcol_lt : h - mEnd < p := by omega
  have hh_eq : h = T * p + (h - mEnd) := by omega
  have hst := (hstateT (h - mEnd) hcol_lt q).1 (hh_eq ▸ h_in_q)
  have hq_eq : q = eΛ cfgT.q := hst.2
  have hsym_eq : cellSym h = eΓ.symm a := (cellSym_iff h hh_lt a).1 h_in_a
  have hhead_eq : cfgT.Tape.head = eΓ.symm a := by
    have htapeT_head : cellSym (T * p + colT) = cfgT.Tape.head := htapeT.2.1
    rw [← htapeT_head, ← hst.1, ← hh_eq, hsym_eq]
  have hM_none : M cfgT.q cfgT.Tape.head = none := by
    rw [Option.isNone_iff_eq_none] at hnone_qa
    rw [hq_eq, eΛ.symm_apply_apply] at hnone_qa
    rw [hhead_eq]
    exact hnone_qa
  have hstep_none : TM0.step M cfgT = none := by simp [TM0.step, hM_none]
  unfold TM0.eval
  change (StateTransition.eval (TM0.step M) (TM0.init l)).Dom
  rw [Part.dom_iff_mem]
  exact ⟨cfgT, StateTransition.mem_eval.2 ⟨hreachT, hstep_none⟩⟩

private lemma haltingFormula_complete (eΓ : Γ ≃ Fin G) (eΛ : Λ ≃ Fin L) (M : TM0.Machine Γ Λ)
    (l : List Γ) (hdom : (TM0.eval M l).Dom) :
    (haltingFormula eΓ eΛ M (l.map eΓ)).holds Fin.elim0 Fin.elim0 := by
  obtain ⟨T, cfg, hcfg0, hsteps, hnoneT⟩ := (tm0_eval_dom_iff M l).1 hdom
  set k := 2 * T + l.length + 5
  set p := 2 ^ k
  have hp_gt : 2 * T + l.length + 4 < p := by
    have hk_lt : k < 2 ^ k := Nat.lt_two_pow_self
    omega
  set mEnd := T * p
  set mLim := (T + 1) * p
  set h₀ := T + 2
  have hp_pos : 0 < p := by positivity
  -- Head column trajectory
  let stepCol : ℕ → ℕ → ℕ := fun t c =>
    match M (cfg t).q (cfg t).Tape.head with
    | some (_, .move .right) => c + 1
    | some (_, .move .left) => c - 1
    | _ => c
  let col : ℕ → ℕ := fun t => @Nat.rec (fun _ => ℕ) h₀ stepCol t
  have hcol0 : col 0 = h₀ := rfl
  have hcol_succ : ∀ t, col (t + 1) = stepCol t (col t) := fun _ => rfl
  have hcol_bounds : ∀ t ≤ T, T + 2 - t ≤ col t ∧ col t ≤ T + 2 + t := by
    intro t
    induction t with
    | zero => intro _; dsimp [hcol0, h₀]; omega
    | succ t ih =>
      intro ht1
      obtain ⟨hl, hu⟩ := ih (by omega)
      rw [hcol_succ]
      change (match M (cfg t).q (cfg t).Tape.head with
        | some (_, .move .right) => col t + 1
        | some (_, .move .left) => col t - 1
        | _ => col t) |> fun c => T + 2 - (t + 1) ≤ c ∧ c ≤ T + 2 + (t + 1)
      cases hM : M (cfg t).q (cfg t).Tape.head with
      | none => dsimp only; omega
      | some act =>
        rcases act with ⟨q', stmt⟩
        cases stmt with
        | write _ => dsimp only; omega
        | move d => cases d <;> (dsimp only; omega)
  -- Grid tape symbols directly from `(cfg t).Tape`
  let gridSym (t c : ℕ) : Γ :=
    if c = col t then (cfg t).Tape.head
    else if col t < c then (cfg t).Tape.right.nth (c - col t - 1)
    else (cfg t).Tape.left.nth (col t - c - 1)
  have hinit_row : ∀ c < p,
      gridSym 0 c =
        if h₀ ≤ c ∧ c < h₀ + l.length then l.getD (c - h₀) default else default := by
    intro c hc
    dsimp only [gridSym]
    simp only [hcol0, hcfg0]
    unfold TM0.init Tape.mk₁ Tape.mk₂ Tape.mk'
    cases l with
    | nil =>
      simp only [ListBlank.head_mk, List.headI_nil, ListBlank.tail_mk, List.tail_nil,
        listBlank_nth_mk, List.getD_nil, List.length_nil]
      split_ifs <;> rfl
    | cons a r =>
      simp only [ListBlank.head_mk, List.headI_cons, ListBlank.tail_mk, List.tail_cons,
        listBlank_nth_mk, List.getD_nil, List.length_cons]
      by_cases h1 : c = h₀
      · subst h1
        simp
      · by_cases h2 : h₀ < c
        · simp only [h1, h2, ↓reduceIte]
          split_ifs with h3
          · cases hdiff : c - h₀ with
            | zero => omega
            | succ j =>
              simp [List.getD_eq_getElem?_getD]
          · have hge : r.length ≤ c - h₀ - 1 := by omega
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
        · simp only [h1, h2, ↓reduceIte]
          split_ifs with h3
          · omega
          · rfl
  have hTapeRel : ∀ t ≤ T, TapeRel p (gridSym t) (col t) (cfg t).Tape := by
    intro t
    induction t with
    | zero =>
      intro _
      rw [hcfg0, hcol0]
      refine tapeRel_init (by omega) ?_ ?_
      · intro i hi
        have hlt : h₀ + i < p := by omega
        refine ⟨hlt, ?_⟩
        rw [hinit_row (h₀ + i) hlt]
        have hcond : h₀ ≤ h₀ + i ∧ h₀ + i < h₀ + l.length := by omega
        simp only [hcond, and_self, ↓reduceIte, Nat.add_sub_cancel_left,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      · intro c hc hcond
        rw [hinit_row c hc]
        have hnot : ¬ (h₀ ≤ c ∧ c < h₀ + l.length) := by omega
        simp [hnot]
    | succ t ih =>
      intro ht1
      have ht := ih (by omega)
      have hst := hsteps t (by omega)
      simp only [TM0.step, Option.map_eq_some_iff] at hst
      rcases hst with ⟨⟨q', stmt⟩, hM, hcfg_eq⟩
      obtain ⟨hbl, hbu⟩ := hcol_bounds t (by omega)
      have hsame_from_rel : ∀ {c' : ℕ} {t' : Tape Γ}, TapeRel p (fun c => gridSym (t + 1) c) c' t' →
          True := fun _ => trivial
      -- Show `gridSym (t + 1)` matches the step-updated row of `gridSym t`
      have hstep_rel : TapeRel p (gridSym (t + 1)) (col (t + 1)) (cfg (t + 1)).Tape := by
        -- First get the relation for the expected updated row, then show `gridSym (t + 1)` agrees with it on `[0, p)`!
        cases stmt with
        | write b =>
          have hcol_eq : col (t + 1) = col t := by rw [hcol_succ]; simp [stepCol, hM]
          have htape_eq : (cfg (t + 1)).Tape = (cfg t).Tape.write b := by rw [← hcfg_eq]
          let expRow : ℕ → Γ := fun c => if c = col t then b else gridSym t c
          have hexp : TapeRel p expRow (col t) ((cfg t).Tape.write b) :=
            tapeRel_write ht (by simp [expRow]) (fun c _ hne => by simp [expRow, hne])
          have hagree : ∀ c < p, gridSym (t + 1) c = expRow c := by
            intro c hc
            dsimp only [gridSym, expRow]
            simp only [hcol_eq, htape_eq]
            by_cases h1 : c = col t
            · subst h1; simp [Tape.write]
            · by_cases h2 : col t < c
              · simp only [h1, h2, ↓reduceIte, Tape.write]
              · simp only [h1, h2, ↓reduceIte, Tape.write]
          rw [hcol_eq, htape_eq]
          refine ⟨hexp.1, by rw [hagree _ hexp.1]; exact hexp.2.1, ?_, ?_⟩
          · intro j
            have hR := hexp.2.2.1 j
            by_cases hlt : col t + 1 + j < p
            · simp only [hlt, ↓reduceIte] at hR ⊢
              rw [hagree _ hlt, hR]
            · simp only [hlt, ↓reduceIte] at hR ⊢
              exact hR
          · intro j
            have hL := hexp.2.2.2 j
            by_cases hle : j + 1 ≤ col t
            · simp only [hle, ↓reduceIte] at hL ⊢
              rw [hagree _ (by have := hexp.1; omega), hL]
            · simp only [hle, ↓reduceIte] at hL ⊢
              exact hL
        | move dir =>
          cases dir with
          | right =>
            have hcol_eq : col (t + 1) = col t + 1 := by rw [hcol_succ]; simp [stepCol, hM]
            have htape_eq : (cfg (t + 1)).Tape = (cfg t).Tape.move .right := by rw [← hcfg_eq]
            have hexp : TapeRel p (gridSym t) (col t + 1) ((cfg t).Tape.move .right) :=
              tapeRel_move_right ht (by omega) (fun _ _ => rfl)
            have hagree : ∀ c < p, gridSym (t + 1) c = gridSym t c := by
              intro c hc
              dsimp only [gridSym]
              simp only [hcol_eq, htape_eq]
              by_cases h1 : c = col t + 1
              · subst h1; simp only [↓reduceIte]; exact hexp.2.1.symm
              · by_cases h2 : col t + 1 < c
                · simp only [h1, h2, ↓reduceIte]
                  have hR := hexp.2.2.1 (c - (col t + 1) - 1)
                  have heq : col t + 1 + 1 + (c - (col t + 1) - 1) = c := by omega
                  rw [heq] at hR
                  simp only [hc, ↓reduceIte] at hR; exact hR.symm
                · simp only [h1, h2, ↓reduceIte]
                  have hL := hexp.2.2.2 (col t + 1 - c - 1)
                  have hle : col t + 1 - c - 1 + 1 ≤ col t + 1 := by omega
                  have heq : col t + 1 - (col t + 1 - c - 1 + 1) = c := by omega
                  rw [heq] at hL
                  simp only [hle, ↓reduceIte] at hL; exact hL.symm
            rw [hcol_eq, htape_eq]
            refine ⟨hexp.1, by rw [hagree _ hexp.1]; exact hexp.2.1, ?_, ?_⟩
            · intro j
              have hR := hexp.2.2.1 j
              split_ifs with hlt
              · simp only [hlt, ↓reduceIte] at hR
                rw [hagree _ hlt, hR]
              · simp only [hlt, ↓reduceIte] at hR
                exact hR
            · intro j
              have hL := hexp.2.2.2 j
              split_ifs with hle
              · simp only [hle, ↓reduceIte] at hL
                rw [hagree _ (by have := hexp.1; omega), hL]
              · simp only [hle, ↓reduceIte] at hL
                exact hL
          | left =>
            have hcol_eq : col (t + 1) = col t - 1 := by rw [hcol_succ]; simp [stepCol, hM]
            have htape_eq : (cfg (t + 1)).Tape = (cfg t).Tape.move .left := by rw [← hcfg_eq]
            have hexp : TapeRel p (gridSym t) (col t - 1) ((cfg t).Tape.move .left) :=
              tapeRel_move_left ht (by omega) (fun _ _ => rfl)
            have hagree : ∀ c < p, gridSym (t + 1) c = gridSym t c := by
              intro c hc
              dsimp only [gridSym]
              simp only [hcol_eq, htape_eq]
              by_cases h1 : c = col t - 1
              · subst h1; simp only [↓reduceIte]; exact hexp.2.1.symm
              · by_cases h2 : col t - 1 < c
                · simp only [h1, h2, ↓reduceIte]
                  have hR := hexp.2.2.1 (c - (col t - 1) - 1)
                  have heq : col t - 1 + 1 + (c - (col t - 1) - 1) = c := by omega
                  rw [heq] at hR
                  simp only [hc, ↓reduceIte] at hR; exact hR.symm
                · simp only [h1, h2, ↓reduceIte]
                  have hL := hexp.2.2.2 (col t - 1 - c - 1)
                  have hle : col t - 1 - c - 1 + 1 ≤ col t - 1 := by omega
                  have heq : col t - 1 - (col t - 1 - c - 1 + 1) = c := by omega
                  rw [heq] at hL
                  simp only [hle, ↓reduceIte] at hL; exact hL.symm
            rw [hcol_eq, htape_eq]
            refine ⟨hexp.1, by rw [hagree _ hexp.1]; exact hexp.2.1, ?_, ?_⟩
            · intro j
              have hR := hexp.2.2.1 j
              split_ifs with hlt
              · simp only [hlt, ↓reduceIte] at hR
                rw [hagree _ hlt, hR]
              · simp only [hlt, ↓reduceIte] at hR
                exact hR
            · intro j
              have hL := hexp.2.2.2 j
              split_ifs with hle
              · simp only [hle, ↓reduceIte] at hL
                rw [hagree _ (by have := hexp.1; omega), hL]
              · simp only [hle, ↓reduceIte] at hL
                exact hL
      exact hstep_rel
  -- Also record exact row-to-row symbol update lemmas from `hTapeRel`
  have hgrid_write : ∀ t < T, ∀ q' b, M (cfg t).q (cfg t).Tape.head = some (q', .write b) →
      gridSym (t + 1) (col t) = b ∧ ∀ c < p, c ≠ col t → gridSym (t + 1) c = gridSym t c := by
    intro t ht q' b hM
    have hst := hsteps t ht
    simp only [TM0.step, hM, Option.map_some, Option.some.injEq] at hst
    have hcol_eq : col (t + 1) = col t := by rw [hcol_succ]; simp [stepCol, hM]
    obtain ⟨hbl, hbu⟩ := hcol_bounds t (by omega)
    have ht0 := hTapeRel t (by omega)
    have ht1 := hTapeRel (t + 1) (by omega)
    constructor
    · rw [← hcol_eq, ht1.2.1, ← hst]; rfl
    · intro c hc hne
      by_cases hgt : col t < c
      · have h0 := ht0.2.2.1 (c - col t - 1)
        have h1 := ht1.2.2.1 (c - col t - 1)
        rw [hcol_eq] at h1
        have heq : col t + 1 + (c - col t - 1) = c := by omega
        rw [heq] at h0 h1
        simp only [hc, ↓reduceIte] at h0 h1
        rw [h1, h0, ← hst]; rfl
      · have h0 := ht0.2.2.2 (col t - c - 1)
        have h1 := ht1.2.2.2 (col t - c - 1)
        rw [hcol_eq] at h1
        have hle : col t - c - 1 + 1 ≤ col t := by omega
        have heq : col t - (col t - c - 1 + 1) = c := by omega
        rw [heq] at h0 h1
        simp only [hle, ↓reduceIte] at h0 h1
        rw [h1, h0, ← hst]; rfl
  have hgrid_move_right : ∀ t < T, ∀ q', M (cfg t).q (cfg t).Tape.head = some (q', .move .right) →
      ∀ c < p, gridSym (t + 1) c = gridSym t c := by
    intro t ht q' hM c hc
    have hst := hsteps t ht
    simp only [TM0.step, hM, Option.map_some, Option.some.injEq] at hst
    have hcol_eq : col (t + 1) = col t + 1 := by rw [hcol_succ]; simp [stepCol, hM]
    obtain ⟨hbl, hbu⟩ := hcol_bounds t (by omega)
    have hexp : TapeRel p (gridSym t) (col t + 1) ((cfg t).Tape.move .right) :=
      tapeRel_move_right (hTapeRel t (by omega)) (by omega) (fun _ _ => rfl)
    have ht1 := hTapeRel (t + 1) (by omega)
    rw [hcol_eq, ← hst] at ht1
    by_cases h1 : c = col t + 1
    · subst h1; exact ht1.2.1.trans hexp.2.1.symm
    · by_cases h2 : col t + 1 < c
      · have a1 := ht1.2.2.1 (c - (col t + 1) - 1)
        have a2 := hexp.2.2.1 (c - (col t + 1) - 1)
        have heq : col t + 1 + 1 + (c - (col t + 1) - 1) = c := by omega
        rw [heq] at a1 a2
        simp only [hc, ↓reduceIte] at a1 a2
        exact a1.trans a2.symm
      · have a1 := ht1.2.2.2 (col t + 1 - c - 1)
        have a2 := hexp.2.2.2 (col t + 1 - c - 1)
        have hle : col t + 1 - c - 1 + 1 ≤ col t + 1 := by omega
        have heq : col t + 1 - (col t + 1 - c - 1 + 1) = c := by omega
        rw [heq] at a1 a2
        simp only [hle, ↓reduceIte] at a1 a2
        exact a1.trans a2.symm
  have hgrid_move_left : ∀ t < T, ∀ q', M (cfg t).q (cfg t).Tape.head = some (q', .move .left) →
      ∀ c < p, gridSym (t + 1) c = gridSym t c := by
    intro t ht q' hM c hc
    have hst := hsteps t ht
    simp only [TM0.step, hM, Option.map_some, Option.some.injEq] at hst
    have hcol_eq : col (t + 1) = col t - 1 := by rw [hcol_succ]; simp [stepCol, hM]
    obtain ⟨hbl, hbu⟩ := hcol_bounds t (by omega)
    have hexp : TapeRel p (gridSym t) (col t - 1) ((cfg t).Tape.move .left) :=
      tapeRel_move_left (hTapeRel t (by omega)) (by omega) (fun _ _ => rfl)
    have ht1 := hTapeRel (t + 1) (by omega)
    rw [hcol_eq, ← hst] at ht1
    by_cases h1 : c = col t - 1
    · subst h1; exact ht1.2.1.trans hexp.2.1.symm
    · by_cases h2 : col t - 1 < c
      · have a1 := ht1.2.2.1 (c - (col t - 1) - 1)
        have a2 := hexp.2.2.1 (c - (col t - 1) - 1)
        have heq : col t - 1 + 1 + (c - (col t - 1) - 1) = c := by omega
        rw [heq] at a1 a2
        simp only [hc, ↓reduceIte] at a1 a2
        exact a1.trans a2.symm
      · have a1 := ht1.2.2.2 (col t - 1 - c - 1)
        have a2 := hexp.2.2.2 (col t - 1 - c - 1)
        have hle : col t - 1 - c - 1 + 1 ≤ col t - 1 := by omega
        have heq : col t - 1 - (col t - 1 - c - 1 + 1) = c := by omega
        rw [heq] at a1 a2
        simp only [hle, ↓reduceIte] at a1 a2
        exact a1.trans a2.symm
  have hlt_lim_row : ∀ r ≤ T, ∀ c < p, r * p + c < mLim := fun r hr c hc => by
    dsimp only [mLim]
    calc r * p + c < r * p + p := Nat.add_lt_add_left hc _
      _ = (r + 1) * p := by ring
      _ ≤ (T + 1) * p := Nat.mul_le_mul_right p (by omega)
  -- Build the witness nat assignment `v` and Finset assignment `V`
  let v : Fin 4 → ℕ := ![p, mEnd, mLim, h₀]
  have hv0 : v 0 = p := rfl
  have hv1 : v 1 = mEnd := rfl
  have hv2 : v 2 = mLim := rfl
  have hv3 : v 3 = h₀ := rfl
  let Sym : Fin G → Finset ℕ := fun g =>
    (Finset.range mLim).filter (fun x => eΓ (gridSym (x / p) (x % p)) = g)
  let State : Fin L → Finset ℕ := fun q =>
    (Finset.range mLim).filter (fun x => x % p = col (x / p) ∧ eΛ (cfg (x / p)).q = q)
  let V : Fin (G + L) → Finset ℕ := Fin.addCases Sym State
  have hV_sym : ∀ g x, x ∈ V (symVar G L g) ↔
      x < mLim ∧ eΓ (gridSym (x / p) (x % p)) = g := by
    intro g x
    simp [V, symVar, Sym]
  have hV_state : ∀ q x, x ∈ V (stateVar G L q) ↔
      x < mLim ∧ x % p = col (x / p) ∧ eΛ (cfg (x / p)).q = q := by
    intro q x
    simp [V, stateVar, State]
  have hdiv_row : ∀ t c, c < p → (t * p + c) / p = t ∧ (t * p + c) % p = c := by
    intro t c hc
    constructor
    · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp_pos, Nat.div_eq_of_lt hc, zero_add]
    · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
  rw [haltingFormula, holds_exNats]
  refine ⟨v, ?_⟩
  rw [holds_exSets]
  refine ⟨V, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. `initRowF`
    refine ⟨?_, ?_, ?_⟩
    · -- `initHeadF`
      simp only [initHeadF, Formula.holds, holds_bigConj, holds_allNat, holds_impF, holds_ltT,
        List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
        Term.eval, Fin.cons_zero, fin_cons_1, fin_cons_4, hv0, hv3]
      have hh₀_lt_p : h₀ < p := by omega
      have hh₀_lim : h₀ < mLim := by simpa using hlt_lim_row 0 (Nat.zero_le T) h₀ hh₀_lt_p
      refine ⟨?_, ?_, ?_⟩
      · rw [hV_state]
        have hd0 : h₀ / p = 0 := Nat.div_eq_of_lt hh₀_lt_p
        have hm0 : h₀ % p = h₀ := Nat.mod_eq_of_lt hh₀_lt_p
        exact ⟨hh₀_lim, by rw [hd0, hm0, hcol0], by rw [hd0, hcfg0]; rfl⟩
      · rintro _ ⟨q, hne, rfl⟩ hmem
        simp only [Formula.holds, Term.eval, hv3] at hmem
        rw [hV_state] at hmem
        have hd0 : h₀ / p = 0 := Nat.div_eq_of_lt hh₀_lt_p
        rw [hd0, hcfg0] at hmem
        exact hne hmem.2.2.symm
      · rintro x ⟨hx_lt, hx_ne⟩ _ ⟨q, rfl⟩ hmem
        simp only [Formula.holds, Term.eval, Fin.cons_zero] at hmem
        rw [hV_state] at hmem
        have hd0 : x / p = 0 := Nat.div_eq_of_lt hx_lt
        have hm0 : x % p = x := Nat.mod_eq_of_lt hx_lt
        rw [hd0, hm0, hcol0] at hmem
        exact hx_ne hmem.2.1
    · -- `inputCellsRevF`
      rw [holds_inputCellsRevF]
      intro i hi
      simp only [List.length_reverse, List.length_map] at hi
      simp only [hv0, hv3]
      have hlt_p : h₀ + i < p := by omega
      have hlt_lim : h₀ + i < mLim := by simpa using hlt_lim_row 0 (Nat.zero_le T) (h₀ + i) hlt_p
      refine ⟨hlt_p, ?_⟩
      rw [hV_sym]
      refine ⟨hlt_lim, ?_⟩
      have hd0 : (h₀ + i) / p = 0 := Nat.div_eq_of_lt hlt_p
      have hm0 : (h₀ + i) % p = h₀ + i := Nat.mod_eq_of_lt hlt_p
      rw [hd0, hm0]
      have hrev : (l.map eΓ).reverse.reverse[i]'(by simp [hi]) = eΓ l[i] := by simp
      rw [hrev]
      congr 1
      rw [hinit_row (h₀ + i) hlt_p]
      have hcond : h₀ ≤ h₀ + i ∧ h₀ + i < h₀ + l.length := by omega
      simp only [hcond, and_self, ↓reduceIte, Nat.add_sub_cancel_left,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    · -- `outsideDefaultF`
      simp only [outsideDefaultF, holds_allNat, holds_impF, holds_ltT, holds_disjF, holds_leT,
        eval_iterSucc, Formula.holds, Term.eval, Fin.cons_zero, fin_cons_1, fin_cons_4, hv0, hv3,
        List.length_reverse, List.length_map]
      intro x hx hcond
      rw [hV_sym]
      refine ⟨by simpa using hlt_lim_row 0 (Nat.zero_le T) x hx, ?_⟩
      have hd0 : x / p = 0 := Nat.div_eq_of_lt hx
      have hm0 : x % p = x := Nat.mod_eq_of_lt hx
      rw [hd0, hm0]
      congr 1
      rw [hinit_row x hx]
      have hnot : ¬ (h₀ ≤ x ∧ x < h₀ + l.length) := by omega
      simp [hnot]
  · -- 2. `geomF`
    simp only [geomF, Formula.holds, holds_wkFormula, holds_pow2F, holds_isZeroT, holds_ltT,
      Term.eval, Function.comp_apply, Matrix.cons_val_zero]
    have hmEnd_dvd : 2 ^ k ∣ mEnd := ⟨T, by rw [mul_comm]⟩
    refine ⟨⟨k, rfl⟩, (holds_multF _ _ (by simp [v, p])).2 hmEnd_dvd,
      (holds_nextMultF _ _ (by simp [v, p]) hmEnd_dvd).2 (by dsimp [v, mLim, mEnd, p]; ring),
      by dsimp [v, h₀]; omega, by dsimp [v, h₀]; omega⟩
  · -- 3. `uniqueSymF`
    simp only [uniqueSymF, holds_allNat, holds_impF, holds_ltT, Formula.holds, holds_bigDisj,
      holds_bigConj, List.mem_map, List.mem_flatMap, List.mem_filter, List.mem_finRange,
      true_and, decide_eq_true_eq, Term.eval, Fin.cons_zero, fin_cons_3, hv2]
    intro x hx
    refine ⟨⟨_, ⟨eΓ (gridSym (x / p) (x % p)), rfl⟩, (hV_sym _ _).2 ⟨hx, rfl⟩⟩, ?_⟩
    rintro _ ⟨g₁, g₂, hne, rfl⟩ ⟨h1, h2⟩
    simp only [Formula.holds, Term.eval, Fin.cons_zero] at h1 h2
    rw [hV_sym] at h1 h2
    exact hne (h2.2.symm.trans h1.2)
  · -- 4. `transF`
    simp only [transF, holds_allNat, holds_impF, Formula.holds, holds_wkFormula, holds_ltT,
      Term.eval, Fin.cons_zero, fin_cons_1, fin_cons_2, fin_cons_3]
    intro m ⟨hmult_m, hm_lt⟩ m' hnext_m' m'' hnext_m''
    have hm_dvd : 2 ^ k ∣ m := (holds_multF _ _ (by simp [v, p])).1 hmult_m
    have hm'_eq : m' = m + p := (holds_nextMultF _ _ (by simp [v, p]) hm_dvd).1 hnext_m'
    have hm'_dvd : 2 ^ k ∣ m' := by rw [hm'_eq]; exact dvd_add hm_dvd (dvd_refl _)
    have hm''_eq : m'' = m' + p := (holds_nextMultF _ _ (by simp [v, p]) hm'_dvd).1 hnext_m''
    obtain ⟨t, ht_eq⟩ := hm_dvd
    have hm_t : m = t * p := by rw [ht_eq, mul_comm]
    have hm'_t : m' = (t + 1) * p := by rw [hm'_eq, hm_t]; ring
    have hm''_t : m'' = (t + 2) * p := by rw [hm''_eq, hm'_t]; ring
    have ht_lt : t < T := by
      have : t * p < T * p := by simpa [hm_t, v, mEnd] using hm_lt
      exact Nat.lt_of_mul_lt_mul_right this
    obtain ⟨hbl, hbu⟩ := hcol_bounds t (by omega)
    constructor
    · -- Row m has an interior head at `m + col t`
      simp only [holds_bigDisj, List.mem_map, List.mem_finRange,
        true_and]
      refine ⟨m + col t, by omega, by omega, _, ⟨eΛ (cfg t).q, rfl⟩, ?_⟩
      simp only [Formula.holds, Term.eval, Fin.cons_zero]
      rw [hV_state]
      have hdm := hdiv_row t (col t) (by omega)
      rw [hm_t]
      exact ⟨hlt_lim_row t (by omega) (col t) (by omega), by rw [hdm.1, hdm.2], by rw [hdm.1]⟩
    · -- For every interior cell h, state q, symbol a, `stepRuleF` holds
      intro h ⟨hm_lt_h, h_succ_lt⟩
      rw [holds_bigConj]
      intro ψ hψ
      simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hψ
      rcases hψ with ⟨q, a, rfl⟩
      rw [holds_impF]
      rintro ⟨h_in_q, h_in_a⟩
      simp only [Formula.holds, Term.eval, Fin.cons_zero] at h_in_q h_in_a
      rw [hV_state] at h_in_q
      rw [hV_sym] at h_in_a
      have hc_lt : h - m < p := by omega
      have hh_eq_mc : h = t * p + (h - m) := by omega
      have hdm := hdiv_row t (h - m) hc_lt
      rw [hh_eq_mc, hdm.1, hdm.2] at h_in_q h_in_a
      have hh_col : h - m = col t := h_in_q.2.1
      have hq_eq : eΛ (cfg t).q = q := h_in_q.2.2
      have hq_symm : eΛ.symm q = (cfg t).q := by rw [← hq_eq, eΛ.symm_apply_apply]
      have ha_symm : eΓ.symm a = (cfg t).Tape.head := by
        rw [← h_in_a.2, eΓ.symm_apply_apply, hh_col, (hTapeRel t (by omega)).2.1]
      have hst := hsteps t ht_lt
      simp only [TM0.step, Option.map_eq_some_iff] at hst
      rcases hst with ⟨⟨q', stmt⟩, hM, hcfg_eq⟩
      have hsame_inv : ∀ {x x'}, SameOffsetPred p m x m' x' →
          ∃ c < p, x = t * p + c ∧ x' = (t + 1) * p + c := by
        intro x x' hso
        rw [sameOffsetPred_iff ⟨t, by rw [mul_comm]; exact hm_t⟩ ⟨t + 1, by rw [mul_comm]; exact hm'_t⟩] at hso
        refine ⟨x - m, by omega, by omega, by omega⟩
      unfold stepRuleF
      rw [hq_symm, ha_symm, hM]
      cases stmt with
      | write b =>
        dsimp only
        simp only [holds_allNat, holds_impF, holds_wkFormula, holds_sameOffsetF, Formula.holds,
          holds_onlyStateAtF, holds_noOtherHeadF, Term.eval, Fin.cons_zero, fin_cons_1, fin_cons_2, fin_cons_3, fin_cons_4, fin_cons_5,
          Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        intro h' hso_h
        obtain ⟨c, hc, hx_eq, hx'_eq⟩ := hsame_inv hso_h
        have hc_col : c = col t := by omega
        subst hc_col
        have hcol_next : col (t + 1) = col t := by rw [hcol_succ]; simp [stepCol, hM]
        have hq_next : (cfg (t + 1)).q = q' := by rw [← hcfg_eq]
        have hdm' := hdiv_row (t + 1) (col t) hc
        have hwr := hgrid_write t ht_lt q' b hM
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro q₂
          rw [hV_state, hx'_eq, hdm'.1, hdm'.2, hcol_next, hq_next]
          have hlim' : (t + 1) * p + col t < mLim := hlt_lim_row (t + 1) (by omega) (col t) hc
          simp only [hlim', true_and]
          exact ⟨fun h => h.symm, fun h => h.symm⟩
        · rw [hV_sym, hx'_eq, hdm'.1, hdm'.2, hwr.1]
          exact ⟨hlt_lim_row (t + 1) (by omega) (col t) hc, rfl⟩
        · intro x' h1 h2 hne q₂ hmem
          rw [hV_state] at hmem
          have hc' : x' - m' < p := by omega
          have hx'_mc : x' = (t + 1) * p + (x' - m') := by omega
          have hdm'' := hdiv_row (t + 1) (x' - m') hc'
          rw [hx'_mc, hdm''.1, hdm''.2, hcol_next] at hmem
          omega
        · simp only [copyTapeExceptHeadF, holds_allNat, holds_impF, Formula.holds,
            holds_wkFormula, holds_sameOffsetF, holds_bigConj, List.mem_map,
            List.mem_finRange, true_and, Term.eval, Fin.cons_zero, fin_cons_1, fin_cons_2, fin_cons_3, fin_cons_4, fin_cons_5,
            Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          rintro x x' ⟨hso_x, hne_h⟩ _ ⟨g, rfl⟩
          obtain ⟨cx, hcx, hx_c, hx'_c⟩ := hsame_inv hso_x
          have hcx_ne : cx ≠ col t := by omega
          have hdm1 := hdiv_row t cx hcx
          have hdm2 := hdiv_row (t + 1) cx hcx
          simp only [holds_iffF, Formula.holds, Term.eval, Fin.cons_zero, fin_cons_1]
          rw [hV_sym, hV_sym, hx_c, hx'_c, hdm1.1, hdm1.2, hdm2.1, hdm2.2, hwr.2 cx hcx hcx_ne]
          have hlim1 : t * p + cx < mLim := hlt_lim_row t (by omega) cx hcx
          have hlim2 : (t + 1) * p + cx < mLim := hlt_lim_row (t + 1) (by omega) cx hcx
          simp [hlim1, hlim2]
      | move dir =>
        cases dir with
        | right =>
          dsimp only
          simp only [holds_allNat, holds_impF, holds_wkFormula, holds_sameOffsetF, Formula.holds,
            holds_onlyStateAtF, holds_noOtherHeadF, Term.eval, Fin.cons_zero, fin_cons_1, fin_cons_2, fin_cons_3, fin_cons_4, fin_cons_5,
            Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          intro h' hso_h
          obtain ⟨c, hc, hx_eq, hx'_eq⟩ := hsame_inv hso_h
          have hc_col : c = col t := by omega
          subst hc_col
          have hcol_next : col (t + 1) = col t + 1 := by rw [hcol_succ]; simp [stepCol, hM]
          have hq_next : (cfg (t + 1)).q = q' := by rw [← hcfg_eq]
          have hcol1_lt : col t + 1 < p := by omega
          have hdm' := hdiv_row (t + 1) (col t + 1) hcol1_lt
          have hmv := hgrid_move_right t ht_lt q' hM
          refine ⟨?_, ?_, ?_⟩
          · intro q₂
            have hsucc_eq : h'.succ = (t + 1) * p + (col t + 1) := by omega
            rw [hV_state, hsucc_eq, hdm'.1, hdm'.2, hcol_next, hq_next]
            have hlim' : (t + 1) * p + (col t + 1) < mLim := hlt_lim_row (t + 1) (by omega) (col t + 1) hcol1_lt
            simp only [hlim', true_and]
            exact ⟨fun h => h.symm, fun h => h.symm⟩
          · intro x' h1 h2 hne q₂ hmem
            rw [hV_state] at hmem
            have hc' : x' - m' < p := by omega
            have hx'_mc : x' = (t + 1) * p + (x' - m') := by omega
            have hdm'' := hdiv_row (t + 1) (x' - m') hc'
            rw [hx'_mc, hdm''.1, hdm''.2, hcol_next] at hmem
            omega
          · simp only [copyTapeAllF, holds_allNat, holds_impF, holds_wkFormula,
              holds_sameOffsetF, holds_bigConj, List.mem_map, List.mem_finRange,
              true_and, Fin.cons_zero, fin_cons_1, fin_cons_2, fin_cons_3, fin_cons_4, fin_cons_5, Function.comp_apply,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            rintro x x' hso_x _ ⟨g, rfl⟩
            obtain ⟨cx, hcx, hx_c, hx'_c⟩ := hsame_inv hso_x
            have hdm1 := hdiv_row t cx hcx
            have hdm2 := hdiv_row (t + 1) cx hcx
            simp only [holds_iffF, Formula.holds, Term.eval, Fin.cons_zero, fin_cons_1]
            rw [hV_sym, hV_sym, hx_c, hx'_c, hdm1.1, hdm1.2, hdm2.1, hdm2.2, hmv cx hcx]
            have hlim1 : t * p + cx < mLim := hlt_lim_row t (by omega) cx hcx
            have hlim2 : (t + 1) * p + cx < mLim := hlt_lim_row (t + 1) (by omega) cx hcx
            simp [hlim1, hlim2]
        | left =>
          dsimp only
          simp only [holds_allNat, holds_impF, holds_wkFormula, holds_sameOffsetF, Formula.holds,
            holds_onlyStateAtF, holds_noOtherHeadF, Term.eval, Fin.cons_zero, fin_cons_1, fin_cons_2, fin_cons_3, fin_cons_4, fin_cons_5,
            Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          intro h' hso_h hL hhL
          obtain ⟨c, hc, hx_eq, hx'_eq⟩ := hsame_inv hso_h
          have hc_col : c = col t := by omega
          subst hc_col
          have hcol_next : col (t + 1) = col t - 1 := by rw [hcol_succ]; simp [stepCol, hM]
          have hq_next : (cfg (t + 1)).q = q' := by rw [← hcfg_eq]
          have hcol1_lt : col t - 1 < p := by omega
          have hhL_eq : hL = (t + 1) * p + (col t - 1) := by omega
          have hdm' := hdiv_row (t + 1) (col t - 1) hcol1_lt
          have hmv := hgrid_move_left t ht_lt q' hM
          refine ⟨?_, ?_, ?_⟩
          · intro q₂
            rw [hV_state, hhL_eq, hdm'.1, hdm'.2, hcol_next, hq_next]
            have hlim' : (t + 1) * p + (col t - 1) < mLim := hlt_lim_row (t + 1) (by omega) (col t - 1) hcol1_lt
            simp only [hlim', true_and]
            exact ⟨fun h => h.symm, fun h => h.symm⟩
          · intro x' h1 h2 hne q₂ hmem
            rw [hV_state] at hmem
            have hc' : x' - m' < p := by omega
            have hx'_mc : x' = (t + 1) * p + (x' - m') := by omega
            have hdm'' := hdiv_row (t + 1) (x' - m') hc'
            rw [hx'_mc, hdm''.1, hdm''.2, hcol_next] at hmem
            omega
          · simp only [copyTapeAllF, holds_allNat, holds_impF, holds_wkFormula,
              holds_sameOffsetF, holds_bigConj, List.mem_map, List.mem_finRange,
              true_and, Fin.cons_zero, Fin.cons_succ, fin_cons_1, fin_cons_2, fin_cons_3, fin_cons_4, fin_cons_5, Function.comp_apply, 
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            rintro x x' hso_x _ ⟨g, rfl⟩
            obtain ⟨cx, hcx, hx_c, hx'_c⟩ := hsame_inv hso_x
            have hdm1 := hdiv_row t cx hcx
            have hdm2 := hdiv_row (t + 1) cx hcx
            simp only [holds_iffF, Formula.holds, Term.eval, Fin.cons_zero, fin_cons_1, Function.comp_apply, id_eq]
            rw [hV_sym, hV_sym, hx_c, hx'_c, hdm1.1, hdm1.2, hdm2.1, hdm2.2, hmv cx hcx]
            have hlim1 : t * p + cx < mLim := hlt_lim_row t (by omega) cx hcx
            have hlim2 : (t + 1) * p + cx < mLim := hlt_lim_row (t + 1) (by omega) cx hcx
            simp [hlim1, hlim2]
  · -- 5. `haltRowF`
    simp only [haltRowF, Formula.holds, holds_leT, holds_ltT, holds_bigDisj, List.mem_flatMap,
      List.mem_map, List.mem_filter, List.mem_finRange, true_and, Term.eval,
      Fin.cons_zero, fin_cons_2, fin_cons_3]
    obtain ⟨hbl, hbu⟩ := hcol_bounds T (le_refl T)
    have hcolT_lt : col T < p := by omega
    have hM_none : M (cfg T).q (cfg T).Tape.head = none := by
      simp only [TM0.step, Option.map_eq_none_iff] at hnoneT
      exact hnoneT
    have hdmT := hdiv_row T (col T) hcolT_lt
    refine ⟨T * p + col T, by simp [hv1, mEnd],
      by simpa [hv2] using hlt_lim_row T (le_refl T) (col T) hcolT_lt,
      _, ⟨eΛ (cfg T).q, eΓ (cfg T).Tape.head, ?_, rfl⟩, ?_⟩
    · rw [eΛ.symm_apply_apply, eΓ.symm_apply_apply, hM_none]
      rfl
    · simp only [Formula.holds, Term.eval, Fin.cons_zero]
      refine ⟨?_, ?_⟩
      · rw [hV_state, hdmT.1, hdmT.2]
        exact ⟨hlt_lim_row T (le_refl T) (col T) hcolT_lt, rfl, rfl⟩
      · rw [hV_sym, hdmT.1, hdmT.2, (hTapeRel T (le_refl T)).2.1]
        exact ⟨hlt_lim_row T (le_refl T) (col T) hcolT_lt, rfl⟩

private lemma haltingFormula_holds_iff (eΓ : Γ ≃ Fin G) (eΛ : Λ ≃ Fin L) (M : TM0.Machine Γ Λ)
    (l : List Γ) :
    (haltingFormula eΓ eΛ M (l.map eΓ)).holds Fin.elim0 Fin.elim0 ↔ (TM0.eval M l).Dom :=
  ⟨haltingFormula_sound eΓ eΛ M l, haltingFormula_complete eΓ eΛ M l⟩

end GridFormula

/-! ### Section 6: Primitive Recursive Formula Encoding and Undecidability Disproof -/

private lemma primrec_natPair : Primrec₂ Nat.pair := by
  have h : Primrec (fun p : ℕ × ℕ =>
      if p.2 - p.1 = 0 then p.1 * p.1 + p.1 + p.2 else p.2 * p.2 + p.1) :=
    Primrec.ite (Primrec.eq.comp (Primrec.nat_sub.comp Primrec.snd Primrec.fst) (Primrec.const 0))
      (Primrec.nat_add.comp (Primrec.nat_add.comp
        (Primrec.nat_mul.comp Primrec.fst Primrec.fst) Primrec.fst) Primrec.snd)
      (Primrec.nat_add.comp (Primrec.nat_mul.comp Primrec.snd Primrec.snd) Primrec.fst)
  refine h.of_eq fun ⟨a, b⟩ => ?_
  unfold Nat.pair
  by_cases hab : a < b
  · have hne : b - a ≠ 0 := by omega
    simp [hab, hne]
  · have h0 : b - a = 0 := by omega
    simp [hab, h0]

private def iterPair (tag : ℕ) (k x : ℕ) : ℕ :=
  (Nat.pair tag)^[k] x

private lemma primrec_iterPair_const (tag k : ℕ) : Primrec (fun x => iterPair tag k x) := by
  induction k with
  | zero => exact Primrec.id
  | succ k ih =>
    have h : (fun x => iterPair tag (k + 1) x) = fun x => Nat.pair tag (iterPair tag k x) := by
      funext x
      simp [iterPair, Function.iterate_succ_apply']
    rw [h]
    exact primrec_natPair.comp (Primrec.const tag) ih

private lemma primrec_iterPair_right (tag base : ℕ) : Primrec (fun k => iterPair tag k base) := by
  have hg : Primrec₂ (fun (_ : Unit) (p : ℕ × ℕ) => Nat.pair tag p.2) :=
    primrec_natPair.comp (Primrec.const tag) (Primrec.snd.comp Primrec.snd)
  have h2 : Primrec₂ (fun (_ : Unit) (k : ℕ) => @Nat.rec (fun _ => ℕ) base (fun _ ih => Nat.pair tag ih) k) :=
    Primrec.nat_rec (Primrec.const base : Primrec fun _ : Unit => base) hg
  refine (h2.comp (Primrec.const ()) Primrec.id).of_eq fun k => ?_
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [iterPair, Function.iterate_succ_apply']
    exact congrArg (Nat.pair tag) ih

private def leCode (uCode tCode : ℕ) : ℕ :=
  let cStep :=
    Nat.pair 2 (Nat.pair 4 (Nat.pair 2
      (Nat.pair 2 (Nat.pair 3
        (Nat.pair (Nat.pair 1 (Nat.pair (Nat.pair 1 (Nat.pair 0 0)) 0))
          (Nat.pair 2 (Nat.pair 1 (Nat.pair (Nat.pair 0 0) 0))))))))
  let cGuard := Nat.pair 3 (Nat.pair (Nat.pair 1 (Nat.pair uCode 0)) cStep)
  Nat.pair 2 (Nat.pair 5 (Nat.pair 2
    (Nat.pair 2 (Nat.pair 3 (Nat.pair cGuard (Nat.pair 2 (Nat.pair 1 (Nat.pair tCode 0))))))))

private lemma code_leT {n s : ℕ} (t u : Term n) :
    (leT (s := s) t u).code = leCode u.code t.code := rfl

private lemma code_ltT {n s : ℕ} (t u : Term n) :
    (ltT (s := s) t u).code = leCode u.code (Nat.pair 1 t.code) := rfl

private lemma primrec_leCode (uCode : ℕ) : Primrec (fun tCode => leCode uCode tCode) := by
  unfold leCode
  have hp := primrec_natPair
  exact hp.comp (Primrec.const 2) (hp.comp (Primrec.const 5) (hp.comp (Primrec.const 2)
    (hp.comp (Primrec.const 2) (hp.comp (Primrec.const 3)
      (hp.comp (Primrec.const _) (hp.comp (Primrec.const 2)
        (hp.comp (Primrec.const 1) (hp.comp Primrec.id (Primrec.const 0)))))))))

private def inputCellsRevCode {G : ℕ} : List (Fin G) → ℕ
  | [] => (trueF : Formula 4 0).code
  | g :: gs =>
      let tc := iterPair 1 gs.length (Nat.pair 0 3)
      Nat.pair 3 (Nat.pair (inputCellsRevCode gs)
        (Nat.pair 3 (Nat.pair (leCode (Nat.pair 0 0) (Nat.pair 1 tc))
          (Nat.pair 1 (Nat.pair tc g.val)))))

private lemma code_inputCellsRevF (G L : ℕ) (r : List (Fin G)) :
    (inputCellsRevF G L r).code = inputCellsRevCode r := by
  induction r with
  | nil => rfl
  | cons g gs ih =>
    simp only [inputCellsRevF, inputCellsRevCode, Formula.code, ih, code_ltT, code_iterSucc,
      Term.code, iterPair, symVar, Fin.val_castAdd, Fin.val_zero,
      show (3 : Fin 4).val = 3 from rfl]

private lemma primrec_inputCellsRevCode (G : ℕ) :
    Primrec (inputCellsRevCode (G := G)) := by
  have hg : Primrec (fun p : List (Fin G) × Fin G × List (Fin G) × ℕ => p.2.1.val) :=
    Primrec.fin_val.comp (Primrec.fst.comp Primrec.snd)
  have hgs : Primrec (fun p : List (Fin G) × Fin G × List (Fin G) × ℕ => p.2.2.1.length) :=
    Primrec.list_length.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
  have hih : Primrec (fun p : List (Fin G) × Fin G × List (Fin G) × ℕ => p.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have htc : Primrec (fun p : List (Fin G) × Fin G × List (Fin G) × ℕ =>
      iterPair 1 p.2.2.1.length (Nat.pair 0 3)) :=
    (primrec_iterPair_right 1 (Nat.pair 0 3)).comp hgs
  have hlt : Primrec (fun p : List (Fin G) × Fin G × List (Fin G) × ℕ =>
      leCode (Nat.pair 0 0) (Nat.pair 1 (iterPair 1 p.2.2.1.length (Nat.pair 0 3)))) :=
    (primrec_leCode (Nat.pair 0 0)).comp (primrec_natPair.comp (Primrec.const 1) htc)
  have hmem : Primrec (fun p : List (Fin G) × Fin G × List (Fin G) × ℕ =>
      Nat.pair 1 (Nat.pair (iterPair 1 p.2.2.1.length (Nat.pair 0 3)) p.2.1.val)) :=
    primrec_natPair.comp (Primrec.const 1) (primrec_natPair.comp htc hg)
  have hstep : Primrec₂ (fun (_ : List (Fin G)) (p : Fin G × List (Fin G) × ℕ) =>
      let tc := iterPair 1 p.2.1.length (Nat.pair 0 3)
      Nat.pair 3 (Nat.pair p.2.2
        (Nat.pair 3 (Nat.pair (leCode (Nat.pair 0 0) (Nat.pair 1 tc))
          (Nat.pair 1 (Nat.pair tc p.1.val)))))) :=
    primrec_natPair.comp (Primrec.const 3)
      (primrec_natPair.comp hih (primrec_natPair.comp (Primrec.const 3)
        (primrec_natPair.comp hlt hmem)))
  have h := Primrec.list_rec (Primrec.id : Primrec (id : List (Fin G) → List (Fin G)))
    (Primrec.const ((trueF : Formula 4 0).code)) hstep
  refine h.of_eq fun r => ?_
  induction r with
  | nil => rfl
  | cons g gs ih =>
    simp only [inputCellsRevCode, id_eq] at ih ⊢
    rw [← ih]

private lemma primrec_outsideDefaultCode (G L : ℕ) (dΓ : Fin G) :
    Primrec (fun len : ℕ => (outsideDefaultF G L dΓ len).code) := by
  have heq : ∀ len : ℕ,
      (outsideDefaultF G L dΓ len).code =
        Nat.pair 2 (Nat.pair 4 (Nat.pair 2
          (Nat.pair 2 (Nat.pair 3 (Nat.pair (ltT (n := 5) (s := G + L) (.var 0) (.var 1)).code
            (Nat.pair 2 (Nat.pair 2 (Nat.pair 3
              (Nat.pair (Nat.pair 2 (Nat.pair 3
                (Nat.pair (Nat.pair 2 (ltT (n := 5) (s := G + L) (.var 0) (.var 4)).code)
                  (Nat.pair 2 (leCode (Nat.pair 0 0) (iterPair 1 len (Nat.pair 0 4)))))))
                (Nat.pair 2 (Nat.pair 1 (Nat.pair (Nat.pair 0 0) dΓ.val)))))))))))) := by
    intro len
    simp [outsideDefaultF, allNat, impF, disjF, Formula.code, code_leT, code_iterSucc, Term.code,
      iterPair, symVar, Fin.val_castAdd]
  have hp := primrec_natPair
  have hle : Primrec (fun len => leCode (Nat.pair 0 0) (iterPair 1 len (Nat.pair 0 4))) :=
    (primrec_leCode (Nat.pair 0 0)).comp (primrec_iterPair_right 1 (Nat.pair 0 4))
  refine (hp.comp (Primrec.const 2) (hp.comp (Primrec.const 4) (hp.comp (Primrec.const 2)
    (hp.comp (Primrec.const 2) (hp.comp (Primrec.const 3) (hp.comp (Primrec.const _)
      (hp.comp (Primrec.const 2) (hp.comp (Primrec.const 2) (hp.comp (Primrec.const 3)
        (hp.comp (hp.comp (Primrec.const 2) (hp.comp (Primrec.const 3)
          (hp.comp (Primrec.const _) (hp.comp (Primrec.const 2) hle))))
          (Primrec.const _))))))))))).of_eq fun len => (heq len).symm

private lemma primrec_haltingFormula_code {Γ Λ : Type}
    [Inhabited Γ] [Inhabited Λ]
    (eΓ : Γ ≃ Fin G) (eΛ : Λ ≃ Fin L) (M : TM0.Machine Γ Λ) :
    Primrec (fun l : List (Fin G) => (haltingFormula eΓ eΛ M l).code) := by
  have heq : ∀ l : List (Fin G),
      (haltingFormula eΓ eΛ M l).code =
        iterPair 4 4 (iterPair 5 (G + L)
          (Nat.pair 3 (Nat.pair
            (Nat.pair 3 (Nat.pair (initHeadF G L (eΛ default)).code
              (Nat.pair 3 (Nat.pair (inputCellsRevCode l.reverse)
                (outsideDefaultF G L (eΓ default) l.reverse.length).code))))
            (fixedRestF eΓ eΛ M).code))) := by
    intro l
    simp only [haltingFormula, initRowF, code_exNats, code_exSets, Formula.code,
      code_inputCellsRevF, iterPair]
  have hp := primrec_natPair
  have hrev : Primrec (fun l : List (Fin G) => l.reverse) := Primrec.list_reverse
  have hcells : Primrec (fun l : List (Fin G) => inputCellsRevCode l.reverse) :=
    (primrec_inputCellsRevCode G).comp hrev
  have hout : Primrec (fun l : List (Fin G) =>
      (outsideDefaultF G L (eΓ default) l.reverse.length).code) :=
    (primrec_outsideDefaultCode G L (eΓ default)).comp (Primrec.list_length.comp hrev)
  have hinit : Primrec (fun l : List (Fin G) =>
      Nat.pair 3 (Nat.pair (initHeadF G L (eΛ default)).code
        (Nat.pair 3 (Nat.pair (inputCellsRevCode l.reverse)
          (outsideDefaultF G L (eΓ default) l.reverse.length).code)))) :=
    hp.comp (Primrec.const 3) (hp.comp (Primrec.const _)
      (hp.comp (Primrec.const 3) (hp.comp hcells hout)))
  have hbody : Primrec (fun l : List (Fin G) =>
      Nat.pair 3 (Nat.pair
        (Nat.pair 3 (Nat.pair (initHeadF G L (eΛ default)).code
          (Nat.pair 3 (Nat.pair (inputCellsRevCode l.reverse)
            (outsideDefaultF G L (eΓ default) l.reverse.length).code))))
        (fixedRestF eΓ eΛ M).code)) :=
    hp.comp (Primrec.const 3) (hp.comp hinit (Primrec.const _))
  refine ((primrec_iterPair_const 4 4).comp
    ((primrec_iterPair_const 5 (G + L)).comp hbody)).of_eq fun l => (heq l).symm

private lemma primrec_encTM_map (eΓ : UnivΓ ≃ Fin G) :
    Primrec (fun n : ℕ => (encTM n).map eΓ) := by
  let cCons : Fin G := eΓ (univCell true PartrecToTM2.Γ'.cons)
  let cBit0 : Fin G := eΓ (univCell false PartrecToTM2.Γ'.bit0)
  let cBit1 : Fin G := eΓ (univCell false PartrecToTM2.Γ'.bit1)
  have hbit : Primrec (fun p : ℕ × Bool => if p.2 = true then cBit1 else cBit0) :=
    Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const true))
      (Primrec.const cBit1) (Primrec.const cBit0)
  have hmap : Primrec (fun n : ℕ =>
      (natBits n).reverse.map (fun b => if b = true then cBit1 else cBit0)) :=
    Primrec.list_map (Primrec.list_reverse.comp primrec_natBits) hbit
  have hcons : Primrec (fun n : ℕ =>
      cCons :: (natBits n).reverse.map (fun b => if b = true then cBit1 else cBit0)) :=
    Primrec.list_cons.comp (Primrec.const cCons) hmap
  refine hcons.of_eq fun n => ?_
  rw [encTM_eq, List.map_cons, List.map_map]
  congr 1
  apply List.map_congr_left
  intro b _
  cases b <;> rfl

private theorem main_disproof : ¬ (type_of% @OMA.S_mo_512391.main) := by
  rintro ⟨algorithm, hcomp, hspec⟩
  obtain ⟨Λ, hFinΛ, hDecΛ, hInhΛ, M, hM⟩ := exists_universal_tm0
  let eΓ : UnivΓ ≃ Fin (Fintype.card UnivΓ) := Fintype.equivFin UnivΓ
  let eΛ : Λ ≃ Fin (Fintype.card Λ) := Fintype.equivFin Λ
  have hred : Computable (fun n : ℕ => (haltingFormula eΓ eΛ M ((encTM n).map eΓ)).code) :=
    ((primrec_haltingFormula_code eΓ eΛ M).comp (primrec_encTM_map eΓ)).to_comp
  have halg : Computable (fun n : ℕ => algorithm (haltingFormula eΓ eΛ M ((encTM n).map eΓ)).code) :=
    hcomp.comp hred
  have hiff : ∀ n : ℕ,
      algorithm (haltingFormula eΓ eΛ M ((encTM n).map eΓ)).code = true ↔
        (univPartial n).Dom := by
    intro n
    exact (hspec _).trans ((haltingFormula_holds_iff eΓ eΛ M (encTM n)).trans (hM n))
  apply not_computable_univDom
  let _ : DecidablePred (fun n : ℕ => (univPartial n).Dom) :=
    fun n => decidable_of_iff _ (hiff n)
  refine ⟨inferInstance, halg.of_eq fun n => ?_⟩
  cases h : algorithm (haltingFormula eΓ eΛ M ((encTM n).map eΓ)).code with
  | false =>
    have hnot : ¬ (univPartial n).Dom := by
      rw [← hiff n, h]
      exact Bool.false_ne_true
    simp [hnot]
  | true =>
    have hdom : (univPartial n).Dom := (hiff n).1 h
    simp [hdom]

end OMA.S_mo_512391_Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_512391.main) :=
  OMA.S_mo_512391_Disproof.main_disproof

