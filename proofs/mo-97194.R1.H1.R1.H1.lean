import OMAReductions.R_mo_97194_R1_H1_R1

/-!
# Proof of `OMA.R_mo_97194_R1_H1_R1.H1`

We prove that for every odd composite prime power `n = p ^ a > 9` (`p` odd prime, `a ≥ 2`) and
every tournament connection set `S ⊆ ZMod n`, there is a subset `R ⊆ S` containing all non-units
in `S` such that `Cay(ZMod n, R)` decomposes into `|R|` arc-disjoint directed Hamilton cycles.

## Strategy
1. **Exact `p`-ary tree matching:** Every 2-coloring of `(Fin (m + 1) → Fin p)` (`p = 2t + 1`)
   admits a bijection with `Option (Σ d : Fin (m + 1), Fin (t * p ^ (m - d)) × Fin 2)` pairing
   every leaf except one survivor into monochromatic pairs whose first differing coordinate is `d`.
2. **Valuation-matched unit pairing:** Restricting `S` to `{x : ZMod n | x ≡ ±1 (mod p)}` gives a
   2-coloring of `(Fin (a - 1) → Fin p)`. The tree matching produces, for each `1 ≤ b < a`,
   `((p - 1) / 2) * p ^ (a - 1 - b)` pairwise disjoint pairs `(u, v)` of units in `S` with
   `v - u = p ^ b * s` (`p ∤ s`), matching the exact count of non-units `d ∈ S` with `gcd(d, n) = p ^ b`.
3. **Explicit 3-cycle twisted-torus decomposition:** For each matched triple `(d, u, v)` with
   `d = p ^ b * c` and `v = u + p ^ b * s` (`c, s` units), `Cay(ZMod n, {d, u, v})` decomposes
   explicitly into 3 arc-disjoint directed Hamilton cycles via coset switching on `ZMod n ≃ Fin g × ZMod m`.
-/

namespace OMA.MO97194H1

open Finset Equiv
open scoped Classical

-- ============================================================================
-- Section 1: Exact p-ary tree matching
-- ============================================================================

/-- Partition any set of odd cardinality `2 * t + 1` colored by `Bool` into `t` monochromatic
pairs and `1` survivor. -/
private lemma pair_odd_bool :
    ∀ (t : ℕ) {α : Type*} [Fintype α] (_ : Fintype.card α = 2 * t + 1) (c : α → Bool),
      ∃ e : Option (Fin t × Fin 2) ≃ α,
        ∀ i : Fin t, c (e (some (i, 0))) = c (e (some (i, 1))) := by
  intro t
  induction t with
  | zero =>
    intro α _ hcard c
    have h1 : Fintype.card α = 1 := by simpa using hcard
    have hsub : Subsingleton α := Fintype.card_le_one_iff_subsingleton.mp h1.le
    have hne : Nonempty α := Fintype.card_pos_iff.mp (by omega)
    let x0 : α := Classical.arbitrary α
    refine ⟨{
      toFun := fun _ => x0
      invFun := fun _ => none
      left_inv := fun o => by
        cases o with
        | none => rfl
        | some p => exact Fin.elim0 p.1
      right_inv := fun y => Subsingleton.elim x0 y
    }, fun i => Fin.elim0 i⟩
  | succ t ih =>
    intro α _ hcard c
    have hge3 : 3 ≤ Fintype.card α := by omega
    have hex : ∃ a b : α, a ≠ b ∧ c a = c b := by
      by_contra hno
      push Not at hno
      have hinj : Function.Injective c := fun a b hab => by
        by_contra hne; exact hno a b hne hab
      have hle := Fintype.card_le_of_injective c hinj
      simp at hle
      omega
    obtain ⟨a, b, hab, hcab⟩ := hex
    let β := {x : α // x ≠ a ∧ x ≠ b}
    have hcardβ : Fintype.card β = 2 * t + 1 := by
      have h1 : (Finset.univ.erase b |>.erase a).card = Fintype.card α - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩),
          Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ]
        omega
      have h2 : Fintype.card β = (Finset.univ.erase b |>.erase a).card := by
        rw [Fintype.card_subtype]
        congr 1
        ext x
        simp [and_comm]
      omega
    obtain ⟨eβ, hcβ⟩ := ih hcardβ (fun x : β => c x.val)
    let toF : Option (Fin (t + 1) × Fin 2) → α
      | none => (eβ none).val
      | some (i, s) =>
        if h : i.val < t then (eβ (some (⟨i.val, h⟩, s))).val
        else if s = 0 then a else b
    have hinj : Function.Injective toF := by
      intro x y hxy
      cases x with
      | none =>
        cases y with
        | none => rfl
        | some q =>
          rcases q with ⟨j, sj⟩
          dsimp only [toF] at hxy
          by_cases hj : j.val < t
          · rw [dif_pos hj] at hxy
            have := eβ.injective (Subtype.ext hxy); cases this
          · rw [dif_neg hj] at hxy
            by_cases hsj : sj = 0
            · rw [if_pos hsj] at hxy; exact False.elim ((eβ none).property.1 hxy)
            · rw [if_neg hsj] at hxy; exact False.elim ((eβ none).property.2 hxy)
      | some p =>
        rcases p with ⟨i, si⟩
        cases y with
        | none =>
          dsimp only [toF] at hxy
          by_cases hi : i.val < t
          · rw [dif_pos hi] at hxy
            have := eβ.injective (Subtype.ext hxy); cases this
          · rw [dif_neg hi] at hxy
            by_cases hsi : si = 0
            · rw [if_pos hsi] at hxy; exact False.elim ((eβ none).property.1 hxy.symm)
            · rw [if_neg hsi] at hxy; exact False.elim ((eβ none).property.2 hxy.symm)
        | some q =>
          rcases q with ⟨j, sj⟩
          dsimp only [toF] at hxy
          by_cases hi : i.val < t <;> by_cases hj : j.val < t
          · rw [dif_pos hi, dif_pos hj] at hxy
            have h1 := eβ.injective (Subtype.ext hxy)
            injection h1 with h1'
            have h2 : i.val = j.val := congrArg (fun z : Fin t × Fin 2 => z.1.val) h1'
            have h3 : si = sj := congrArg Prod.snd h1'
            rw [Fin.ext h2, h3]
          · rw [dif_pos hi, dif_neg hj] at hxy
            by_cases hsj : sj = 0
            · rw [if_pos hsj] at hxy; exact False.elim ((eβ (some (⟨i.val, hi⟩, si))).property.1 hxy)
            · rw [if_neg hsj] at hxy; exact False.elim ((eβ (some (⟨i.val, hi⟩, si))).property.2 hxy)
          · rw [dif_neg hi, dif_pos hj] at hxy
            by_cases hsi : si = 0
            · rw [if_pos hsi] at hxy; exact False.elim ((eβ (some (⟨j.val, hj⟩, sj))).property.1 hxy.symm)
            · rw [if_neg hsi] at hxy; exact False.elim ((eβ (some (⟨j.val, hj⟩, sj))).property.2 hxy.symm)
          · rw [dif_neg hi, dif_neg hj] at hxy
            have hij : i = j := Fin.ext (by have := i.isLt; have := j.isLt; omega)
            by_cases hsi : si = 0 <;> by_cases hsj : sj = 0
            · rw [hij, hsi, hsj]
            · rw [if_pos hsi, if_neg hsj] at hxy; exact False.elim (hab hxy)
            · rw [if_neg hsi, if_pos hsj] at hxy; exact False.elim (hab hxy.symm)
            · have hs : si = sj := by fin_cases si <;> fin_cases sj <;> simp_all
              rw [hij, hs]
    have hcardEq : Fintype.card (Option (Fin (t + 1) × Fin 2)) = Fintype.card α := by
      simp [hcard]; ring
    have hbij : Function.Bijective toF :=
      (Fintype.bijective_iff_injective_and_card toF).mpr ⟨hinj, hcardEq⟩
    refine ⟨Equiv.ofBijective toF hbij, fun i => ?_⟩
    simp only [Equiv.ofBijective_apply, toF]
    by_cases hi : i.val < t
    · rw [dif_pos hi, dif_pos hi]; exact hcβ ⟨i.val, hi⟩
    · rw [dif_neg hi, dif_neg hi]; simp [hcab]

/-- Exact `p`-ary tree matching: for `p = 2 * t + 1` (`1 ≤ t`), any 2-coloring of
`Fin (m + 1) → Fin p` admits an equivalence with `Option (Σ d : Fin (m + 1), Fin (t * p ^ (m - d)) × Fin 2)`
pairing leaves into monochromatic pairs whose first differing coordinate is `d`. -/
private lemma tree_match (t : ℕ) (ht : 1 ≤ t) :
    ∀ (m : ℕ) (col : (Fin (m + 1) → Fin (2 * t + 1)) → Bool),
      ∃ e : Option (Σ d : Fin (m + 1), Fin (t * (2 * t + 1) ^ (m - d.val)) × Fin 2) ≃
          (Fin (m + 1) → Fin (2 * t + 1)),
        (∀ d i, col (e (some ⟨d, i, 0⟩)) = col (e (some ⟨d, i, 1⟩))) ∧
        (∀ d i (j : Fin (m + 1)), j < d → e (some ⟨d, i, 0⟩) j = e (some ⟨d, i, 1⟩) j) ∧
        (∀ d i, e (some ⟨d, i, 0⟩) d ≠ e (some ⟨d, i, 1⟩) d) := by
  let p := 2 * t + 1
  intro m
  induction m with
  | zero =>
    intro col
    have hcard : Fintype.card (Fin 1 → Fin p) = 2 * t + 1 := by simp [p]
    obtain ⟨e0, hc0⟩ := pair_odd_bool t hcard col
    let idxEquiv : Option (Σ d : Fin 1, Fin (t * p ^ (0 - d.val)) × Fin 2) ≃ Option (Fin t × Fin 2) :=
      Equiv.optionCongr
        { toFun := fun ⟨d, i, s⟩ => (⟨i.val, by have := i.isLt; simp [Fin.eq_zero d] at this; exact this⟩, s)
          invFun := fun (i, s) => ⟨0, ⟨i.val, by simp [i.isLt]⟩, s⟩
          left_inv := fun ⟨d, i, s⟩ => by
            have hd : d = 0 := Fin.eq_zero d
            subst hd; rfl
          right_inv := fun ⟨i, s⟩ => rfl }
    refine ⟨idxEquiv.trans e0, ?_, ?_, ?_⟩
    · intro d i
      have hd : d = 0 := Fin.eq_zero d
      subst hd
      exact hc0 ⟨i.val, by simpa using i.isLt⟩
    · intro d i j hj
      have hd : d = 0 := Fin.eq_zero d
      subst hd
      exact False.elim (Nat.not_lt_zero j.val hj)
    · intro d i heq
      have hd : d = 0 := Fin.eq_zero d
      subst hd
      have hfn : (idxEquiv.trans e0) (some ⟨0, i, 0⟩) = (idxEquiv.trans e0) (some ⟨0, i, 1⟩) := by
        funext j; rw [Fin.eq_zero j]; exact heq
      have h01 := (idxEquiv.trans e0).injective hfn
      injection h01 with h01'
      have h01'' : (0 : Fin 2) = 1 := congrArg (fun z : (Σ d : Fin 1, Fin (t * p ^ (0 - d.val)) × Fin 2) => z.2.2) h01'
      exact absurd h01'' (by decide)
  | succ m ih =>
    intro col
    -- Split `Fin (m + 2) → Fin p` into prefix `w : Fin (m + 1) → Fin p` and last coordinate `Fin p`
    let snoc (w : Fin (m + 1) → Fin p) (x : Fin p) : Fin (m + 2) → Fin p := Fin.snoc w x
    have snoc_inj : ∀ {w1 w2 : Fin (m + 1) → Fin p} {x1 x2 : Fin p},
        snoc w1 x1 = snoc w2 x2 → w1 = w2 ∧ x1 = x2 := by
      intro w1 w2 x1 x2 h
      have hx : x1 = x2 := by
        have := congrFun h (Fin.last (m + 1))
        simpa [snoc] using this
      have hw : w1 = w2 := by
        funext j
        have := congrFun h j.castSucc
        simpa [snoc] using this
      exact ⟨hw, hx⟩
    -- Partition each twig `w` into 1 survivor and `t` monochromatic pairs
    have htwig : ∀ w : Fin (m + 1) → Fin p,
        ∃ ew : Option (Fin t × Fin 2) ≃ Fin p,
          ∀ j : Fin t, col (snoc w (ew (some (j, 0)))) = col (snoc w (ew (some (j, 1)))) := fun w =>
      pair_odd_bool t (by simp [p]) (fun x => col (snoc w x))
    let ew : (Fin (m + 1) → Fin p) → (Option (Fin t × Fin 2) ≃ Fin p) :=
      fun w => Classical.choose (htwig w)
    have hew : ∀ w (j : Fin t),
        col (snoc w (ew w (some (j, 0)))) = col (snoc w (ew w (some (j, 1)))) :=
      fun w => Classical.choose_spec (htwig w)
    -- Apply IH to survivors
    obtain ⟨es, hcs, hpre_s, hdif_s⟩ := ih (fun w => col (snoc w (ew w none)))
    -- Apply IH to each pair slot `j : Fin t`
    have hrec : ∀ j : Fin t,
        ∃ ej : Option (Σ d : Fin (m + 1), Fin (t * p ^ (m - d.val)) × Fin 2) ≃ (Fin (m + 1) → Fin p),
          (∀ d i, col (snoc (ej (some ⟨d, i, 0⟩)) (ew (ej (some ⟨d, i, 0⟩)) (some (j, 0)))) =
                  col (snoc (ej (some ⟨d, i, 1⟩)) (ew (ej (some ⟨d, i, 1⟩)) (some (j, 0))))) ∧
          (∀ d i (l : Fin (m + 1)), l < d → ej (some ⟨d, i, 0⟩) l = ej (some ⟨d, i, 1⟩) l) ∧
          (∀ d i, ej (some ⟨d, i, 0⟩) d ≠ ej (some ⟨d, i, 1⟩) d) :=
      fun j => ih (fun w => col (snoc w (ew w (some (j, 0)))))
    let ej : Fin t → (Option (Σ d : Fin (m + 1), Fin (t * p ^ (m - d.val)) × Fin 2) ≃ (Fin (m + 1) → Fin p)) :=
      fun j => Classical.choose (hrec j)
    have hej_col : ∀ j d i,
        col (snoc (ej j (some ⟨d, i, 0⟩)) (ew (ej j (some ⟨d, i, 0⟩)) (some (j, 0)))) =
        col (snoc (ej j (some ⟨d, i, 1⟩)) (ew (ej j (some ⟨d, i, 1⟩)) (some (j, 0)))) :=
      fun j => (Classical.choose_spec (hrec j)).1
    have hej_pre : ∀ j d i (l : Fin (m + 1)), l < d →
        ej j (some ⟨d, i, 0⟩) l = ej j (some ⟨d, i, 1⟩) l :=
      fun j => (Classical.choose_spec (hrec j)).2.1
    have hej_dif : ∀ j d i,
        ej j (some ⟨d, i, 0⟩) d ≠ ej j (some ⟨d, i, 1⟩) d :=
      fun j => (Classical.choose_spec (hrec j)).2.2
    -- Assemble the bijection for height m + 2
    let toF : Option (Σ d : Fin (m + 2), Fin (t * p ^ (m + 1 - d.val)) × Fin 2) → (Fin (m + 2) → Fin p)
      | none => snoc (es none) (ew (es none) none)
      | some ⟨d, i, side⟩ =>
        if hd : d.val < m + 1 then
          let d' : Fin (m + 1) := ⟨d.val, hd⟩
          let N := t * p ^ (m - d.val)
          have hNpos : 0 < N := by positivity
          have hpow : t * p ^ (m + 1 - d.val) = p * N := by
            have hsub : m + 1 - d.val = (m - d.val) + 1 := by omega
            rw [hsub, pow_succ']; dsimp [N]; ring
          let q := i.val / N
          let r := i.val % N
          have hq : q < p := by
            have hi : i.val < p * N := lt_of_lt_of_eq i.isLt hpow
            exact Nat.div_lt_of_lt_mul (by rw [mul_comm N p]; exact hi)
          have hr : r < N := Nat.mod_lt _ hNpos
          if hq0 : q = 0 then
            let w := es (some ⟨d', ⟨r, hr⟩, side⟩)
            snoc w (ew w none)
          else
            let j : Fin t := ⟨(q - 1) / 2, by omega⟩
            let bit : Fin 2 := ⟨(q - 1) % 2, Nat.mod_lt _ (by decide)⟩
            let w := ej j (some ⟨d', ⟨r, hr⟩, side⟩)
            snoc w (ew w (some (j, bit)))
        else
          have hi_lt : i.val < t := by
            have heq : t * p ^ (m + 1 - d.val) = t := by
              have h0 : m + 1 - d.val = 0 := by omega
              rw [h0, pow_zero, mul_one]
            exact lt_of_lt_of_eq i.isLt heq
          let j : Fin t := ⟨i.val, hi_lt⟩
          let w := ej j none
          snoc w (ew w (some (j, side)))
    have hinj : Function.Injective toF := by
      have unpack : ∀ a b, toF a = toF b → a = b := by
        intro a b hab
        cases a with
        | none =>
          cases b with
          | none => rfl
          | some sb =>
            rcases sb with ⟨db, ib, sb⟩
            dsimp only [toF] at hab
            split_ifs at hab with hdb hqb0
            · obtain ⟨hw, _⟩ := snoc_inj hab
              have := es.injective hw; cases this
            · obtain ⟨hw, hx⟩ := snoc_inj hab
              rw [hw] at hx
              have := (ew _).injective hx; cases this
            · obtain ⟨hw, hx⟩ := snoc_inj hab
              rw [hw] at hx
              have := (ew _).injective hx; cases this
        | some sa =>
          rcases sa with ⟨da, ia, sa⟩
          cases b with
          | none =>
            dsimp only [toF] at hab
            split_ifs at hab with hda hqa0
            · obtain ⟨hw, _⟩ := snoc_inj hab
              have := es.injective hw; cases this
            · obtain ⟨hw, hx⟩ := snoc_inj hab
              rw [hw] at hx
              have := (ew _).injective hx; cases this
            · obtain ⟨hw, hx⟩ := snoc_inj hab
              rw [hw] at hx
              have := (ew _).injective hx; cases this
          | some sb =>
            rcases sb with ⟨db, ib, sb⟩
            dsimp only [toF] at hab
            split_ifs at hab with hda hqa0 hdb hqb0 hdb2 hqb02
            · obtain ⟨hw0, _⟩ := snoc_inj hab
              have hw := es.injective hw0
              injection hw with hw'
              have hdeq : da.val = db.val :=
                congrArg (fun z : (Σ d : Fin (m + 1), Fin (t * p ^ (m - d.val)) × Fin 2) => z.1.val) hw'
              have hda_eq_db : da = db := Fin.ext hdeq
              subst hda_eq_db
              have hpair := eq_of_heq (Sigma.ext_iff.mp hw').2
              have hreq : ia.val % (t * p ^ (m - da.val)) = ib.val % (t * p ^ (m - da.val)) :=
                congrArg (fun z : Fin (t * p ^ (m - da.val)) × Fin 2 => z.1.val) hpair
              have hseq : sa = sb := congrArg Prod.snd hpair
              have hieq : ia = ib := Fin.ext (by
                have h1 := Nat.div_add_mod ia.val (t * p ^ (m - da.val))
                have h2 := Nat.div_add_mod ib.val (t * p ^ (m - da.val))
                rw [hqa0] at h1; rw [hqb0] at h2; omega)
              rw [hieq, hseq]
            · obtain ⟨hw, hx⟩ := snoc_inj hab
              rw [hw] at hx
              have := (ew _).injective hx; cases this
            · obtain ⟨hw, hx⟩ := snoc_inj hab
              rw [hw] at hx
              have := (ew _).injective hx; cases this
            · obtain ⟨hw, hx⟩ := snoc_inj hab
              rw [hw] at hx
              have := (ew _).injective hx; cases this
            · obtain ⟨hw, hx⟩ := snoc_inj hab
              rw [hw] at hx
              have htag := (ew _).injective hx
              injection htag with htag'
              have hqa_lt : ia.val / (t * p ^ (m - da.val)) < p := by
                have hpow : t * p ^ (m + 1 - da.val) = p * (t * p ^ (m - da.val)) := by
                  have hsub : m + 1 - da.val = (m - da.val) + 1 := by omega
                  rw [hsub, pow_succ']; ring
                exact Nat.div_lt_of_lt_mul (lt_of_lt_of_eq ia.isLt (by rw [hpow, mul_comm]))
              have hqb_lt : ib.val / (t * p ^ (m - db.val)) < p := by
                have hpow : t * p ^ (m + 1 - db.val) = p * (t * p ^ (m - db.val)) := by
                  have hsub : m + 1 - db.val = (m - db.val) + 1 := by omega
                  rw [hsub, pow_succ']; ring
                exact Nat.div_lt_of_lt_mul (lt_of_lt_of_eq ib.isLt (by rw [hpow, mul_comm]))
              have hj_eq : (⟨(ia.val / (t * p ^ (m - da.val)) - 1) / 2, by omega⟩ : Fin t) =
                  ⟨(ib.val / (t * p ^ (m - db.val)) - 1) / 2, by omega⟩ := congrArg Prod.fst htag'
              have hbit_eq : (ia.val / (t * p ^ (m - da.val)) - 1) % 2 =
                  (ib.val / (t * p ^ (m - db.val)) - 1) % 2 :=
                congrArg (fun z : Fin t × Fin 2 => z.2.val) htag'
              have hq_eq : ia.val / (t * p ^ (m - da.val)) = ib.val / (t * p ^ (m - db.val)) := by
                have h1 : (ia.val / (t * p ^ (m - da.val)) - 1) / 2 =
                    (ib.val / (t * p ^ (m - db.val)) - 1) / 2 := congrArg Fin.val hj_eq
                have ha_div := Nat.div_add_mod (ia.val / (t * p ^ (m - da.val)) - 1) 2
                have hb_div := Nat.div_add_mod (ib.val / (t * p ^ (m - db.val)) - 1) 2
                have hqa_pos : 1 ≤ ia.val / (t * p ^ (m - da.val)) := Nat.pos_of_ne_zero hqa0
                have hqb_pos : 1 ≤ ib.val / (t * p ^ (m - db.val)) := Nat.pos_of_ne_zero hqb02
                omega
              rw [hj_eq] at hw
              have hw' := (ej _).injective hw
              injection hw' with hw''
              have hdeq : da.val = db.val :=
                congrArg (fun z : (Σ d : Fin (m + 1), Fin (t * p ^ (m - d.val)) × Fin 2) => z.1.val) hw''
              have hda_eq_db : da = db := Fin.ext hdeq
              subst hda_eq_db
              have hpair := eq_of_heq (Sigma.ext_iff.mp hw'').2
              have hreq : ia.val % (t * p ^ (m - da.val)) = ib.val % (t * p ^ (m - da.val)) :=
                congrArg (fun z : Fin (t * p ^ (m - da.val)) × Fin 2 => z.1.val) hpair
              have hseq : sa = sb := congrArg Prod.snd hpair
              have hieq : ia = ib := Fin.ext (by
                have h1 := Nat.div_add_mod ia.val (t * p ^ (m - da.val))
                have h2 := Nat.div_add_mod ib.val (t * p ^ (m - da.val))
                rw [← h1, ← h2, hq_eq, hreq])
              rw [hieq, hseq]
            · obtain ⟨hw, hx⟩ := snoc_inj hab
              rw [hw] at hx
              have htag := (ew _).injective hx
              injection htag with htag'
              have hqa_lt : ia.val / (t * p ^ (m - da.val)) < p := by
                have hpow : t * p ^ (m + 1 - da.val) = p * (t * p ^ (m - da.val)) := by
                  have hsub : m + 1 - da.val = (m - da.val) + 1 := by omega
                  rw [hsub, pow_succ']; ring
                exact Nat.div_lt_of_lt_mul (lt_of_lt_of_eq ia.isLt (by rw [hpow, mul_comm]))
              have hib_lt : ib.val < t := lt_of_lt_of_eq ib.isLt (by
                have h0 : m + 1 - db.val = 0 := by omega
                rw [h0, pow_zero, mul_one])
              have hj_eq : (⟨(ia.val / (t * p ^ (m - da.val)) - 1) / 2, by omega⟩ : Fin t) =
                  ⟨ib.val, hib_lt⟩ := congrArg Prod.fst htag'
              rw [hj_eq] at hw
              have := (ej _).injective hw; cases this
            · obtain ⟨hw, hx⟩ := snoc_inj hab
              rw [hw] at hx
              have := (ew _).injective hx; cases this
            · obtain ⟨hw, hx⟩ := snoc_inj hab
              rw [hw] at hx
              have htag := (ew _).injective hx
              injection htag with htag'
              have hqb_lt : ib.val / (t * p ^ (m - db.val)) < p := by
                have hpow : t * p ^ (m + 1 - db.val) = p * (t * p ^ (m - db.val)) := by
                  have hsub : m + 1 - db.val = (m - db.val) + 1 := by omega
                  rw [hsub, pow_succ']; ring
                exact Nat.div_lt_of_lt_mul (lt_of_lt_of_eq ib.isLt (by rw [hpow, mul_comm]))
              have hia_lt : ia.val < t := lt_of_lt_of_eq ia.isLt (by
                have h0 : m + 1 - da.val = 0 := by omega
                rw [h0, pow_zero, mul_one])
              have hj_eq : (⟨ia.val, hia_lt⟩ : Fin t) =
                  ⟨(ib.val / (t * p ^ (m - db.val)) - 1) / 2, by omega⟩ := congrArg Prod.fst htag'
              rw [hj_eq] at hw
              have := (ej _).injective hw; cases this
            · obtain ⟨hw, hx⟩ := snoc_inj hab
              rw [hw] at hx
              have htag := (ew _).injective hx
              injection htag with htag'
              have hdeq : da = db := Fin.ext (by have := da.isLt; have := db.isLt; omega)
              subst hdeq
              have hieq : ia = ib := Fin.ext (congrArg (fun z : Fin t × Fin 2 => z.1.val) htag')
              have hseq : sa = sb := congrArg Prod.snd htag'
              rw [hieq, hseq]
      exact unpack
    have hcard_sum : ∀ k : ℕ, 1 + ∑ d : Fin (k + 1), t * p ^ (k - d.val) * 2 = p ^ (k + 1) := by
      intro k
      induction k with
      | zero => simp [p]; ring
      | succ k ihk =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last, Nat.sub_self, pow_zero, mul_one]
        have hstep : ∑ x : Fin (k + 1), t * p ^ (k + 1 - x.val) * 2 =
            p * ∑ x : Fin (k + 1), t * p ^ (k - x.val) * 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          have hsub : k + 1 - x.val = (k - x.val) + 1 := by omega
          rw [hsub, pow_succ']; ring
        rw [hstep]
        have hp_eq : p = 2 * t + 1 := rfl
        rw [pow_succ']
        nlinarith [ihk]
    have hcardEq :
        Fintype.card (Option (Σ d : Fin (m + 2), Fin (t * p ^ (m + 1 - d.val)) × Fin 2)) =
        Fintype.card (Fin (m + 2) → Fin p) := by
      simp only [Fintype.card_option, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_pi, Finset.prod_const, Finset.card_univ]
      rw [add_comm]
      exact hcard_sum (m + 1)
    have hbij : Function.Bijective toF :=
      (Fintype.bijective_iff_injective_and_card toF).mpr ⟨hinj, hcardEq⟩
    refine ⟨Equiv.ofBijective toF hbij, ?_, ?_, ?_⟩
    · intro d i
      simp only [Equiv.ofBijective_apply, toF]
      split_ifs with hd hq0
      · exact hcs ⟨d.val, hd⟩ _
      · have hq_lt : i.val / (t * p ^ (m - d.val)) < p := by
          have hpow : t * p ^ (m + 1 - d.val) = p * (t * p ^ (m - d.val)) := by
            have hsub : m + 1 - d.val = (m - d.val) + 1 := by omega
            rw [hsub, pow_succ']; ring
          exact Nat.div_lt_of_lt_mul (lt_of_lt_of_eq i.isLt (by rw [hpow, mul_comm]))
        let j : Fin t := ⟨(i.val / (t * p ^ (m - d.val)) - 1) / 2, by omega⟩
        rcases (by omega : (i.val / (t * p ^ (m - d.val)) - 1) % 2 = 0 ∨
            (i.val / (t * p ^ (m - d.val)) - 1) % 2 = 1) with hb0 | hb1
        · have hbit : (⟨(i.val / (t * p ^ (m - d.val)) - 1) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = 0 :=
            Fin.ext hb0
          simp only [hbit]
          exact hej_col j ⟨d.val, hd⟩ _
        · have hbit : (⟨(i.val / (t * p ^ (m - d.val)) - 1) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = 1 :=
            Fin.ext hb1
          simp only [hbit]
          rw [← hew _ j, ← hew _ j]
          exact hej_col j ⟨d.val, hd⟩ _
      · exact hew _ _
    · intro d i l hl
      simp only [Equiv.ofBijective_apply, toF]
      have hl' : l.val < m + 1 := by omega
      have hcast : l = (⟨l.val, hl'⟩ : Fin (m + 1)).castSucc := Fin.ext rfl
      rw [hcast]
      split_ifs with hd hq0
      · simp only [snoc, Fin.snoc_castSucc]
        exact hpre_s ⟨d.val, hd⟩ _ ⟨l.val, hl'⟩ hl
      · simp only [snoc, Fin.snoc_castSucc]
        exact hej_pre _ ⟨d.val, hd⟩ _ ⟨l.val, hl'⟩ hl
      · simp only [snoc, Fin.snoc_castSucc]
    · intro d i
      simp only [Equiv.ofBijective_apply, toF]
      split_ifs with hd hq0
      · change snoc _ _ (⟨d.val, hd⟩ : Fin (m + 1)).castSucc ≠ snoc _ _ (⟨d.val, hd⟩ : Fin (m + 1)).castSucc
        simp only [snoc, Fin.snoc_castSucc]
        exact hdif_s ⟨d.val, hd⟩ _
      · change snoc _ _ (⟨d.val, hd⟩ : Fin (m + 1)).castSucc ≠ snoc _ _ (⟨d.val, hd⟩ : Fin (m + 1)).castSucc
        simp only [snoc, Fin.snoc_castSucc]
        exact hej_dif _ ⟨d.val, hd⟩ _
      · have hdl : d = Fin.last (m + 1) := Fin.ext (by simp only [Fin.val_last]; have := d.isLt; omega)
        have hsnoc_eq : ∀ (w : Fin (m + 1) → Fin p) (x : Fin p), snoc w x d = x := fun w x => by
          rw [hdl]; simp only [snoc, Fin.snoc_last]
        rw [hsnoc_eq, hsnoc_eq]
        intro heq
        have h01 := (ew _).injective heq
        simp at h01

-- ============================================================================
-- Section 2: Prime-power twisted-torus 3-cycle decomposition
-- ============================================================================

private lemma isUnit_zmod_pow_iff {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) (x : ZMod (p ^ a)) :
    IsUnit x ↔ ¬ p ∣ x.val := by
  have : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
  have ha0 : 0 < a := by omega
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  rw [ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff ha0,
    Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]

private lemma coprime_of_isUnit_zmod_pow {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    {x : ZMod (p ^ a)} (hx : IsUnit x) : Nat.Coprime x.val p := by
  have : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
  have ha0 : 0 < a := by omega
  have hc := (ZMod.isUnit_iff_coprime x.val (p ^ a)).mp (by simpa using hx)
  exact (Nat.coprime_pow_right_iff ha0 x.val p).mp hc

/-- Explicit 3-cycle Hamilton decomposition of `Cay(ZMod (p ^ a), {d, u, v})` when
`d = p ^ b * c` and `v = u + p ^ b * s` with `u, c, s` units and `1 ≤ b < a`. -/
private lemma triple_decomp {p a b : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hb1 : 1 ≤ b) (hba : b < a)
    {u c s : ZMod (p ^ a)} (hu : IsUnit u) (hc : IsUnit c) (hs : IsUnit s) :
    let n := p ^ a
    let g := p ^ b
    let d : ZMod n := (g : ZMod n) * c
    let v : ZMod n := u + (g : ZMod n) * s
    ∃ f1 f2 f3 : Perm (ZMod n),
      (∀ x, f1 x - x ∈ ({d, u, v} : Finset (ZMod n))) ∧
      (∀ x, f2 x - x ∈ ({d, u, v} : Finset (ZMod n))) ∧
      (∀ x, f3 x - x ∈ ({d, u, v} : Finset (ZMod n))) ∧
      (∀ x, f1 x ≠ f2 x ∧ f1 x ≠ f3 x ∧ f2 x ≠ f3 x) ∧
      (∀ z, ∃ r : ℕ, (f1 ^ r) 0 = z) ∧
      (∀ z, ∃ r : ℕ, (f2 ^ r) 0 = z) ∧
      (∀ z, ∃ r : ℕ, (f3 ^ r) 0 = z) := by
  intro n g d v
  have ha1 : 1 ≤ a := by omega
  let m := p ^ (a - b)
  have hm_ge_p : p ≤ m := by
    have : 1 ≤ a - b := by omega
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (a - b) := Nat.pow_le_pow_right hp.pos this
  have hg_ge_p : p ≤ g := by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ b := Nat.pow_le_pow_right hp.pos hb1
  have hp3 : 3 ≤ p := by
    have h2 := hp.two_le
    rcases hp_odd with ⟨r, hr⟩
    omega
  have hgm : g * m = n := by dsimp [g, m, n]; rw [← pow_add]; congr 1; omega
  have hg_pos : 0 < g := pow_pos hp.pos b
  have hm_pos : 0 < m := pow_pos hp.pos (a - b)
  have hn_pos : 0 < n := pow_pos hp.pos a
  have : NeZero n := ⟨hn_pos.ne'⟩
  have : NeZero g := ⟨hg_pos.ne'⟩
  have : NeZero m := ⟨hm_pos.ne'⟩
  have : Fact p.Prime := ⟨hp⟩
  have hg_dvd_n : g ∣ n := ⟨m, hgm.symm⟩
  have hm_dvd_n : m ∣ n := ⟨g, by rw [mul_comm]; exact hgm.symm⟩
  have hp_dvd_g : p ∣ g := dvd_pow_self p (by omega : b ≠ 0)
  have hp_dvd_m : p ∣ m := dvd_pow_self p (by omega : a - b ≠ 0)
  have hp_dvd_n : p ∣ n := dvd_pow_self p (by omega : a ≠ 0)
  -- Choose `1 ≤ k < p ≤ g` with `p ∣ u.val + k * s.val`
  have hu_cop : Nat.Coprime u.val p := coprime_of_isUnit_zmod_pow hp ha1 hu
  have hc_cop : Nat.Coprime c.val p := coprime_of_isUnit_zmod_pow hp ha1 hc
  have hs_cop : Nat.Coprime s.val p := coprime_of_isUnit_zmod_pow hp ha1 hs
  have hup_ne : (u.val : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ u.val := (ZMod.natCast_eq_zero_iff u.val p).mp h0
    exact (Nat.Prime.coprime_iff_not_dvd hp).mp hu_cop.symm hdvd
  have hsp_ne : (s.val : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ s.val := (ZMod.natCast_eq_zero_iff s.val p).mp h0
    exact (Nat.Prime.coprime_iff_not_dvd hp).mp hs_cop.symm hdvd
  let kp : ZMod p := -((u.val : ZMod p)) * (s.val : ZMod p)⁻¹
  have hkp_ne : kp ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hup_ne) (inv_ne_zero hsp_ne)
  let k : ℕ := kp.val
  have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero (fun h0 => hkp_ne (by
    rw [← ZMod.natCast_zmod_val kp, show kp.val = 0 from h0, Nat.cast_zero]))
  have hk_lt_p : k < p := ZMod.val_lt kp
  have hk_lt_g : k < g := lt_of_lt_of_le hk_lt_p hg_ge_p
  have hk_dvd : p ∣ u.val + k * s.val := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [show (k : ZMod p) = kp from ZMod.natCast_zmod_val kp]
    dsimp [kp]
    rw [mul_assoc, inv_mul_cancel₀ hsp_ne, mul_one, add_neg_cancel]
  -- Closed-form coset offsets `W r` for `0 ≤ r ≤ g`
  let W : ℕ → ZMod n := fun r => (r : ZMod n) * u + ((min r k : ℕ) : ZMod n) * ((g : ZMod n) * s)
  let wStep : Fin g → ZMod n := fun r => if r.val < k then v else u
  let tStep : Fin g → ZMod n := fun r => if r.val < k then u else v
  have hW_step : ∀ r : Fin g, W r.val + wStep r = W (r.val + 1) := by
    intro r
    dsimp only [W, wStep, v]
    split_ifs with hlt
    · have h1 : min r.val k = r.val := Nat.min_eq_left hlt.le
      have h2 : min (r.val + 1) k = r.val + 1 := Nat.min_eq_left (by omega)
      rw [h1, h2]; push_cast; ring
    · have h1 : min r.val k = k := Nat.min_eq_right (by omega)
      have h2 : min (r.val + 1) k = k := Nat.min_eq_right (by omega)
      rw [h1, h2]; push_cast; ring
  have hW_g : W g = (g : ZMod n) * (u + (k : ZMod n) * s) := by
    dsimp only [W]
    rw [Nat.min_eq_right hk_lt_g.le]
    ring
  -- Helper: casting from `ZMod m` to `ZMod n` via `g * ·`
  have hmd : ∀ y : ZMod m, (y.val : ZMod n) * (g : ZMod n) =
      ((y.val * g : ℕ) : ZMod n) := fun y => by push_cast; rfl
  have hcast_mul_g : ∀ x y : ℕ, (x : ZMod m) = (y : ZMod m) →
      (x : ZMod n) * (g : ZMod n) = (y : ZMod n) * (g : ZMod n) := by
    intro x y hxy
    have hdvd : (m : ℤ) ∣ (x : ℤ) - (y : ℤ) := by
      have := (ZMod.intCast_eq_intCast_iff x y m).mp (by simpa using hxy)
      exact Int.modEq_iff_dvd.mp this.symm
    have hdvdn : (n : ℤ) ∣ ((x : ℤ) - (y : ℤ)) * g := by
      rcases hdvd with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      have hgmz : (n : ℤ) = (g : ℤ) * (m : ℤ) := by exact_mod_cast hgm.symm
      rw [hgmz, hq]; ring
    have heqz : (((x : ℤ) * (g : ℤ) : ℤ) : ZMod n) = (((y : ℤ) * (g : ℤ) : ℤ) : ZMod n) := by
      rw [ZMod.intCast_eq_intCast_iff]
      exact Int.modEq_iff_dvd.mpr (by
        rcases hdvdn with ⟨q, hq⟩; exact ⟨-q, by linear_combination -hq⟩)
    simpa using heqz
  -- Coordinate equivalence `coord : Fin g × ZMod m ≃ ZMod n`
  let coordFun : Fin g × ZMod m → ZMod n := fun ⟨r, j⟩ => W r.val + (j.val : ZMod n) * d
  have hcoord_inj : Function.Injective coordFun := by
    rintro ⟨r1, j1⟩ ⟨r2, j2⟩ heq
    dsimp only [coordFun] at heq
    have hproj := congrArg (ZMod.castHom hg_dvd_n (ZMod g)) heq
    simp only [map_add, map_mul, W, d, map_natCast, ZMod.natCast_self, zero_mul, mul_zero,
      add_zero] at hproj
    have hu_g : IsUnit (ZMod.castHom hg_dvd_n (ZMod g) u) := hu.map _
    have hr_eq_mod : (r1.val : ZMod g) = (r2.val : ZMod g) := hu_g.mul_right_cancel hproj
    have hr_eq : r1 = r2 := Fin.ext (by
      have h1 := congrArg ZMod.val hr_eq_mod
      rwa [ZMod.val_natCast_of_lt r1.isLt, ZMod.val_natCast_of_lt r2.isLt] at h1)
    subst hr_eq
    have hj_d : (j1.val : ZMod n) * d = (j2.val : ZMod n) * d := add_left_cancel heq
    have hj_g : (j1.val : ZMod n) * (g : ZMod n) = (j2.val : ZMod n) * (g : ZMod n) := by
      have : (j1.val : ZMod n) * (g : ZMod n) * c = (j2.val : ZMod n) * (g : ZMod n) * c := by
        simpa [d, mul_assoc] using hj_d
      exact hc.mul_right_cancel this
    have hj_z : ((j1.val * g : ℕ) : ZMod n) = ((j2.val * g : ℕ) : ZMod n) := by
      simpa [Nat.cast_mul] using hj_g
    have hdvdn : (n : ℤ) ∣ (j2.val : ℤ) * g - (j1.val : ℤ) * g := by
      have := (ZMod.natCast_eq_natCast_iff (j1.val * g) (j2.val * g) n).mp hj_z
      have hmod := Int.natCast_modEq_iff.mpr this
      simpa [Nat.cast_mul] using Int.modEq_iff_dvd.mp hmod
    have hdvdm : (m : ℤ) ∣ (j2.val : ℤ) - (j1.val : ℤ) := by
      rcases hdvdn with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      have hgmz : (n : ℤ) = (g : ℤ) * (m : ℤ) := by exact_mod_cast hgm.symm
      have hgz : (g : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
      apply mul_left_cancel₀ hgz
      calc (g : ℤ) * ((j2.val : ℤ) - (j1.val : ℤ))
          = (j2.val : ℤ) * (g : ℤ) - (j1.val : ℤ) * (g : ℤ) := by ring
        _ = (n : ℤ) * q := hq
        _ = (g : ℤ) * ((m : ℤ) * q) := by rw [hgmz]; ring
    have hj_eq : j1 = j2 := by
      have hmodn : j1.val ≡ j2.val [MOD m] := Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hdvdm)
      have : (j1.val : ZMod m) = (j2.val : ZMod m) := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmodn
      simpa using this
    rw [hj_eq]
  have hcoord_card : Fintype.card (Fin g × ZMod m) = Fintype.card (ZMod n) := by
    simp [hgm]
  let coord : Fin g × ZMod m ≃ ZMod n :=
    Equiv.ofBijective coordFun ((Fintype.bijective_iff_injective_and_card coordFun).mpr
      ⟨hcoord_inj, hcoord_card⟩)
  -- `δ, σ ∈ ZMod m` such that `W g = δ.val * d` and `g * s = σ.val * d`
  let cm : ZMod m := ZMod.castHom hm_dvd_n (ZMod m) c
  let um : ZMod m := ZMod.castHom hm_dvd_n (ZMod m) u
  let sm : ZMod m := ZMod.castHom hm_dvd_n (ZMod m) s
  have hcm_u : IsUnit cm := hc.map _
  have hsm_u : IsUnit sm := hs.map _
  let cmInv : ZMod m := (hcm_u.unit⁻¹ : (ZMod m)ˣ)
  have hcm_inv : cmInv * cm = 1 := Units.inv_mul hcm_u.unit
  let δ : ZMod m := (um + (k : ZMod m) * sm) * cmInv
  let σ : ZMod m := sm * cmInv
  have hδ_mul : (δ.val : ZMod n) * d = W g := by
    rw [hW_g]
    have hmod : ((δ.val * c.val : ℕ) : ZMod m) = ((u.val + k * s.val : ℕ) : ZMod m) := by
      push_cast
      rw [ZMod.natCast_zmod_val δ]
      have hcval : (c.val : ZMod m) = cm := by
        rw [← ZMod.natCast_zmod_val c]; simp [cm]
      have huval : (u.val : ZMod m) = um := by
        rw [← ZMod.natCast_zmod_val u]; simp [um]
      have hsval : (s.val : ZMod m) = sm := by
        rw [← ZMod.natCast_zmod_val s]; simp [sm]
      rw [hcval, huval, hsval]
      dsimp only [δ]
      rw [mul_assoc, hcm_inv, mul_one]
    have hmul := hcast_mul_g _ _ hmod
    have hc_eq : (c.val : ZMod n) = c := ZMod.natCast_zmod_val c
    have hu_eq : (u.val : ZMod n) = u := ZMod.natCast_zmod_val u
    have hs_eq : (s.val : ZMod n) = s := ZMod.natCast_zmod_val s
    push_cast at hmul
    rw [hc_eq, hu_eq, hs_eq] at hmul
    dsimp only [d]
    calc (δ.val : ZMod n) * ((g : ZMod n) * c)
        = (δ.val : ZMod n) * c * (g : ZMod n) := by ring
      _ = (u + (k : ZMod n) * s) * (g : ZMod n) := hmul
      _ = (g : ZMod n) * (u + (k : ZMod n) * s) := by ring
  have hσ_mul : (σ.val : ZMod n) * d = (g : ZMod n) * s := by
    have hmod : ((σ.val * c.val : ℕ) : ZMod m) = (s.val : ZMod m) := by
      push_cast
      rw [ZMod.natCast_zmod_val σ]
      have hcval : (c.val : ZMod m) = cm := by rw [← ZMod.natCast_zmod_val c]; simp [cm]
      have hsval : (s.val : ZMod m) = sm := by rw [← ZMod.natCast_zmod_val s]; simp [sm]
      rw [hcval, hsval]; dsimp only [σ]; rw [mul_assoc, hcm_inv, mul_one]
    have hmul := hcast_mul_g _ _ hmod
    have hc_eq : (c.val : ZMod n) = c := ZMod.natCast_zmod_val c
    have hs_eq : (s.val : ZMod n) = s := ZMod.natCast_zmod_val s
    push_cast at hmul
    rw [hc_eq, hs_eq] at hmul
    dsimp only [d]
    calc (σ.val : ZMod n) * ((g : ZMod n) * c)
        = (σ.val : ZMod n) * c * (g : ZMod n) := by ring
      _ = s * (g : ZMod n) := hmul
      _ = (g : ZMod n) * s := by ring
  have hadd_d : ∀ j1 j2 : ZMod m,
      ((j1 + j2).val : ZMod n) * d = (j1.val : ZMod n) * d + (j2.val : ZMod n) * d := by
    intro j1 j2
    have hmod : (((j1 + j2).val : ℕ) : ZMod m) = ((j1.val + j2.val : ℕ) : ZMod m) := by
      push_cast; simp
    have hmul := hcast_mul_g _ _ hmod
    push_cast at hmul
    dsimp only [d]
    calc ((j1 + j2).val : ZMod n) * ((g : ZMod n) * c)
        = ((j1 + j2).val : ZMod n) * (g : ZMod n) * c := by ring
      _ = ((j1.val : ZMod n) + (j2.val : ZMod n)) * (g : ZMod n) * c := by rw [hmul]
      _ = (j1.val : ZMod n) * ((g : ZMod n) * c) + (j2.val : ZMod n) * ((g : ZMod n) * c) := by ring
  have hneg_d : ∀ j : ZMod m, ((-j).val : ZMod n) * d = -((j.val : ZMod n) * d) := by
    intro j
    have h := hadd_d j (-j)
    rw [add_neg_cancel, ZMod.val_zero, Nat.cast_zero, zero_mul] at h
    exact eq_neg_of_add_eq_zero_right h.symm
  have hone_d : ((1 : ZMod m).val : ZMod n) * d = d := by
    have h1 : (1 : ZMod m).val = 1 := by
      rw [← Nat.cast_one, ZMod.val_natCast_of_lt (by omega)]
    rw [h1, Nat.cast_one, one_mul]
  -- Basic torus permutations `H`, `V`, `D`, `F1`
  let H : Perm (Fin g × ZMod m) :=
    { toFun := fun ⟨r, j⟩ => (r, j + 1)
      invFun := fun ⟨r, j⟩ => (r, j - 1)
      left_inv := fun ⟨r, j⟩ => by simp
      right_inv := fun ⟨r, j⟩ => by simp }
  let V : Perm (Fin g × ZMod m) :=
    { toFun := fun ⟨r, j⟩ => if h : r.val + 1 < g then (⟨r.val + 1, h⟩, j) else (0, j + δ)
      invFun := fun ⟨r, j⟩ =>
        if h : r.val = 0 then (⟨g - 1, by omega⟩, j - δ) else (⟨r.val - 1, by omega⟩, j)
      left_inv := fun ⟨r, j⟩ => by
        dsimp only
        have hrlt := r.isLt
        by_cases h1 : r.val + 1 < g
        · rw [dif_pos h1]; dsimp only; rw [dif_neg (by omega)]
          ext <;> simp
        · rw [dif_neg h1]; dsimp only; rw [dif_pos (by simp)]
          ext
          · simp; omega
          · simp
      right_inv := fun ⟨r, j⟩ => by
        dsimp only
        have hrlt := r.isLt
        by_cases h1 : r.val = 0
        · rw [dif_pos h1]; dsimp only; rw [dif_neg (by omega)]
          ext
          · simp [h1]
          · simp
        · rw [dif_neg h1]; dsimp only; rw [dif_pos (by omega)]
          ext
          · simp; omega
          · simp }
  let D : Perm (Fin g × ZMod m) := H⁻¹ * V
  have hHD : H * D = D * H := by
    ext ⟨r, j⟩
    · simp only [D, H, V, Perm.mul_apply, Perm.inv_def, Equiv.symm_mk, Equiv.coe_fn_mk]
      split_ifs <;> rfl
    · simp only [D, H, V, Perm.mul_apply, Perm.inv_def, Equiv.symm_mk, Equiv.coe_fn_mk]
      split_ifs <;> ring
  have hV_eq : V = H * D := by
    dsimp only [D]; rw [← mul_assoc, mul_inv_cancel, one_mul]
  -- Check how `H` and `V` act on `coord`
  have hcoord_H : ∀ x, coord (H x) = coord x + d := by
    rintro ⟨r, j⟩
    change W r.val + ((j + 1).val : ZMod n) * d = W r.val + (j.val : ZMod n) * d + d
    rw [hadd_d, hone_d]; ring
  have hcoord_V : ∀ x, coord (V x) = coord x + wStep x.1 := by
    rintro ⟨r, j⟩
    have hrlt := r.isLt
    change coordFun (if h : r.val + 1 < g then (⟨r.val + 1, h⟩, j) else (0, j + δ)) =
      W r.val + (j.val : ZMod n) * d + wStep r
    split_ifs with hr
    · dsimp only [coordFun]; rw [← hW_step r]; ring
    · dsimp only [coordFun]
      have hrg : r.val + 1 = g := by omega
      have h0 : ((0 : Fin g).val) = 0 := rfl
      rw [h0, show W 0 = 0 from by simp [W], zero_add, hadd_d, hδ_mul,
        show W g = W (r.val + 1) from congrArg W hrg.symm, ← hW_step r]
      ring
  -- Define `F1` corresponding to `+ tStep r`
  let shift1 : Fin g → ZMod m := fun r => if r.val < k then -σ else σ
  let F1 : Perm (Fin g × ZMod m) :=
    { toFun := fun ⟨r, j⟩ =>
        if h : r.val + 1 < g then (⟨r.val + 1, h⟩, j + shift1 r) else (0, j + δ + shift1 r)
      invFun := fun ⟨r, j⟩ =>
        if h : r.val = 0 then (⟨g - 1, by omega⟩, j - δ - shift1 ⟨g - 1, by omega⟩)
        else (⟨r.val - 1, by omega⟩, j - shift1 ⟨r.val - 1, by omega⟩)
      left_inv := fun ⟨r, j⟩ => by
        dsimp only
        have hrlt := r.isLt
        by_cases h1 : r.val + 1 < g
        · rw [dif_pos h1]; dsimp only; rw [dif_neg (by omega)]
          ext
          · simp
          · have : (⟨r.val + 1 - 1, by omega⟩ : Fin g) = r := Fin.ext (by simp)
            rw [this]; ring
        · rw [dif_neg h1]; dsimp only; rw [dif_pos (by simp)]
          ext
          · simp; omega
          · have : (⟨g - 1, by omega⟩ : Fin g) = r := Fin.ext (by dsimp only; omega)
            rw [this]; ring
      right_inv := fun ⟨r, j⟩ => by
        dsimp only
        have hrlt := r.isLt
        by_cases h1 : r.val = 0
        · rw [dif_pos h1]; dsimp only; rw [dif_neg (by omega)]
          ext
          · simp [h1]
          · simp; ring
        · rw [dif_neg h1]; dsimp only; rw [dif_pos (by omega)]
          ext
          · simp; omega
          · simp }
  have hcoord_F1 : ∀ x, coord (F1 x) = coord x + tStep x.1 := by
    rintro ⟨r, j⟩
    have hrlt := r.isLt
    have hts : tStep r = wStep r + ((shift1 r).val : ZMod n) * d := by
      dsimp only [tStep, wStep, shift1, v]
      split_ifs
      · rw [hneg_d, hσ_mul]; ring
      · rw [hσ_mul]
    change coordFun (if h : r.val + 1 < g then (⟨r.val + 1, h⟩, j + shift1 r) else (0, j + δ + shift1 r)) =
      W r.val + (j.val : ZMod n) * d + tStep r
    rw [hts]
    split_ifs with hr
    · dsimp only [coordFun]; rw [hadd_d, ← hW_step r]; ring
    · dsimp only [coordFun]
      have hrg : r.val + 1 = g := by omega
      have h0 : ((0 : Fin g).val) = 0 := rfl
      rw [h0, show W 0 = 0 from by simp [W], zero_add, hadd_d, hadd_d, hδ_mul,
        show W g = W (r.val + 1) from congrArg W hrg.symm, ← hW_step r]
      ring
  -- Prove `F1` is transitive on `Fin g × ZMod m`
  have hF1_step : ∀ (t : ℕ) (ht : t ≤ g) (j : ZMod m),
      (F1 ^ t) (0, j) =
        if h : t < g then
          (⟨t, h⟩, j + ((t : ZMod m) - 2 * ((min t k : ℕ) : ZMod m)) * σ)
        else
          (0, j + δ + ((g : ZMod m) - 2 * (k : ZMod m)) * σ) := by
    intro t
    induction t with
    | zero =>
      intro _ j
      rw [dif_pos hg_pos]
      ext <;> simp
    | succ t iht =>
      intro ht j
      rw [pow_succ', Perm.mul_apply, iht (by omega) j]
      have hlt : t < g := by omega
      rw [dif_pos hlt]
      dsimp only [F1, Equiv.coe_fn_mk, shift1]
      by_cases h1 : t + 1 < g
      · rw [dif_pos h1, dif_pos h1]
        by_cases h2 : t < k
        · rw [if_pos h2]
          congr 1
          have hm1 : min t k = t := Nat.min_eq_left h2.le
          have hm2 : min (t + 1) k = t + 1 := Nat.min_eq_left (by omega)
          rw [hm1, hm2]; push_cast; ring
        · rw [if_neg h2]
          congr 1
          have hm1 : min t k = k := Nat.min_eq_right (by omega)
          have hm2 : min (t + 1) k = k := Nat.min_eq_right (by omega)
          rw [hm1, hm2]; push_cast; ring
      · rw [dif_neg h1, dif_neg h1]
        have htg : t + 1 = g := by omega
        have h2 : ¬ t < k := by omega
        rw [if_neg h2]
        congr 1
        have hm1 : min t k = k := Nat.min_eq_right (by omega)
        rw [hm1, ← htg]; push_cast; ring
  let Δ1 : ZMod m := δ + ((g : ZMod m) - 2 * (k : ZMod m)) * σ
  have hF1_g : ∀ j : ZMod m, (F1 ^ g) (0, j) = (0, j + Δ1) := by
    intro j
    have h := hF1_step g le_rfl j
    rw [dif_neg (lt_irrefl g)] at h
    simpa [Δ1, add_assoc] using h
  have hΔ1_unit : IsUnit Δ1 := by
    rw [isUnit_zmod_pow_iff hp (by omega : 1 ≤ a - b)]
    intro hpΔ
    have h0 : ZMod.castHom hp_dvd_m (ZMod p) (Δ1 * cm) = 0 := by
      rw [map_mul, show ZMod.castHom hp_dvd_m (ZMod p) Δ1 = 0 from by
        rw [← ZMod.natCast_zmod_val Δ1, map_natCast, ZMod.natCast_eq_zero_iff]; exact hpΔ, zero_mul]
    have hcalc : Δ1 * cm = um + (g : ZMod m) * sm - (k : ZMod m) * sm := by
      dsimp only [Δ1, δ, σ]
      calc ((um + (k : ZMod m) * sm) * cmInv + ((g : ZMod m) - 2 * (k : ZMod m)) * (sm * cmInv)) * cm
          = (um + (k : ZMod m) * sm) * (cmInv * cm) +
            ((g : ZMod m) - 2 * (k : ZMod m)) * sm * (cmInv * cm) := by ring
        _ = um + (g : ZMod m) * sm - (k : ZMod m) * sm := by rw [hcm_inv]; ring
    rw [hcalc] at h0
    simp only [map_sub, map_add, map_mul, map_natCast] at h0
    have hgp : (g : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff g p).mpr hp_dvd_g
    have hum : ZMod.castHom hp_dvd_m (ZMod p) um = (u.val : ZMod p) := by
      dsimp only [um]; conv_lhs => rw [← ZMod.natCast_zmod_val u]
      simp only [map_natCast]
    have hsm : ZMod.castHom hp_dvd_m (ZMod p) sm = (s.val : ZMod p) := by
      dsimp only [sm]; conv_lhs => rw [← ZMod.natCast_zmod_val s]
      simp only [map_natCast]
    rw [hgp, zero_mul, add_zero, hum, hsm] at h0
    have hks : (k : ZMod p) * (s.val : ZMod p) = -(u.val : ZMod p) := by
      rw [show (k : ZMod p) = kp from ZMod.natCast_zmod_val kp]
      dsimp [kp]; rw [mul_assoc, inv_mul_cancel₀ hsp_ne, mul_one]
    rw [hks, sub_neg_eq_add, ← two_mul] at h0
    have h2ne : (2 : ZMod p) ≠ 0 := by
      change ((2 : ℕ) : ZMod p) ≠ 0
      rw [Ne, ZMod.natCast_eq_zero_iff]; intro h2; have := Nat.le_of_dvd (by decide) h2; omega
    exact mul_ne_zero h2ne hup_ne h0
  have hF1_trans : ∀ x : Fin g × ZMod m, ∃ r : ℕ, (F1 ^ r) (0, 0) = x := by
    rintro ⟨r, j⟩
    let j0 : ZMod m := j - ((r.val : ZMod m) - 2 * ((min r.val k : ℕ) : ZMod m)) * σ
    let t0 : ℕ := (j0 * (hΔ1_unit.unit⁻¹ : (ZMod m)ˣ)).val
    have hpow_g : ∀ q : ℕ, (F1 ^ (g * q)) (0, 0) = (0, (q : ZMod m) * Δ1) := by
      intro q
      induction q with
      | zero => simp
      | succ q ihq =>
        rw [Nat.mul_succ, add_comm, pow_add, Perm.mul_apply, ihq, hF1_g]
        congr 1; push_cast; ring
    refine ⟨r.val + g * t0, ?_⟩
    rw [pow_add, Perm.mul_apply, hpow_g t0, hF1_step r.val r.isLt.le, dif_pos r.isLt]
    have ht0 : (t0 : ZMod m) * Δ1 = j0 := by
      rw [ZMod.natCast_zmod_val, mul_assoc]
      have : (hΔ1_unit.unit⁻¹ : (ZMod m)ˣ) * Δ1 = 1 := Units.inv_mul hΔ1_unit.unit
      rw [this, mul_one]
    rw [ht0]
    congr 1
    dsimp only [j0]; ring
  -- Now construct `F2` and `F3` using `q = gcd((δ - g).val, m)`
  have hp_dvd_δ : p ∣ δ.val := by
    rw [← ZMod.natCast_eq_zero_iff]
    have h0 : ZMod.castHom hp_dvd_m (ZMod p) (δ * cm) = 0 := by
      have hmul : δ * cm = um + (k : ZMod m) * sm := by
        dsimp only [δ]; rw [mul_assoc, hcm_inv, mul_one]
      rw [hmul, map_add, map_mul, map_natCast]
      have hum : ZMod.castHom hp_dvd_m (ZMod p) um = (u.val : ZMod p) := by
        dsimp only [um]; conv_lhs => rw [← ZMod.natCast_zmod_val u]
        simp only [map_natCast]
      have hsm : ZMod.castHom hp_dvd_m (ZMod p) sm = (s.val : ZMod p) := by
        dsimp only [sm]; conv_lhs => rw [← ZMod.natCast_zmod_val s]
        simp only [map_natCast]
      rw [hum, hsm]
      exact_mod_cast (ZMod.natCast_eq_zero_iff (u.val + k * s.val) p).mpr hk_dvd
    rw [map_mul] at h0
    have hcp_ne : ZMod.castHom hp_dvd_m (ZMod p) cm ≠ 0 := by
      rw [show ZMod.castHom hp_dvd_m (ZMod p) cm = (c.val : ZMod p) from by
        dsimp only [cm]; conv_lhs => rw [← ZMod.natCast_zmod_val c]
        simp only [map_natCast]]
      intro h0c
      exact (Nat.Prime.coprime_iff_not_dvd hp).mp hc_cop.symm
        ((ZMod.natCast_eq_zero_iff c.val p).mp h0c)
    have hδp : ZMod.castHom hp_dvd_m (ZMod p) δ = 0 := (mul_eq_zero.mp h0).resolve_right hcp_ne
    rwa [← ZMod.natCast_zmod_val δ, map_natCast] at hδp
  let diffM : ZMod m := δ - (g : ZMod m)
  have hp_dvd_diff : p ∣ diffM.val := by
    rw [← ZMod.natCast_eq_zero_iff]
    have hcast : (diffM.val : ZMod p) = ZMod.castHom hp_dvd_m (ZMod p) diffM := by
      conv_rhs => rw [← ZMod.natCast_zmod_val diffM]
      rw [map_natCast]
    rw [hcast, map_sub, map_natCast, (ZMod.natCast_eq_zero_iff g p).mpr hp_dvd_g, sub_zero]
    rw [← ZMod.natCast_zmod_val δ, map_natCast, (ZMod.natCast_eq_zero_iff δ.val p).mpr hp_dvd_δ]
  let q : ℕ := Nat.gcd diffM.val m
  have hp_dvd_q : p ∣ q := Nat.dvd_gcd hp_dvd_diff hp_dvd_m
  have hq_dvd_m : q ∣ m := Nat.gcd_dvd_right diffM.val m
  have hq_dvd_diff : q ∣ diffM.val := Nat.gcd_dvd_left diffM.val m
  have hq_pos : 0 < q := Nat.pos_of_ne_zero (fun h0 => by
    have := Nat.dvd_trans (show q ∣ m from hq_dvd_m) (dvd_refl m)
    rw [h0, zero_dvd_iff] at this; exact hm_pos.ne' this)
  have hq_ge_p : p ≤ q := Nat.le_of_dvd hq_pos hp_dvd_q
  have : NeZero q := ⟨hq_pos.ne'⟩
  -- Phase `φ (r, j) = r + j mod q`
  let φ : Fin g × ZMod m → ZMod q := fun ⟨r, j⟩ => (r.val : ZMod q) + ZMod.castHom hq_dvd_m (ZMod q) j
  have hφ_H : ∀ x, φ (H x) = φ x + 1 := by
    rintro ⟨r, j⟩; dsimp only [φ, H, Equiv.coe_fn_mk]; rw [map_add, map_one, add_assoc]
  have hφ_V : ∀ x, φ (V x) = φ x + 1 := by
    rintro ⟨r, j⟩; dsimp only [φ, V, Equiv.coe_fn_mk]
    split_ifs with hr
    · push_cast; ring
    · have hrg : r.val + 1 = g := by omega
      have hdiff0 : ZMod.castHom hq_dvd_m (ZMod q) diffM = 0 := by
        rw [← ZMod.natCast_zmod_val diffM, map_natCast, ZMod.natCast_eq_zero_iff]
        exact hq_dvd_diff
      have hδq : ZMod.castHom hq_dvd_m (ZMod q) δ = (g : ZMod q) := by
        have := congrArg (ZMod.castHom hq_dvd_m (ZMod q)) (show δ = diffM + (g : ZMod m) by
          dsimp [diffM]; ring)
        rw [map_add, hdiff0, zero_add, map_natCast] at this
        exact this
      simp only [Fin.val_zero, Nat.cast_zero, zero_add, map_add, hδq]
      rw [show (g : ZMod q) = ((r.val + 1 : ℕ) : ZMod q) from congrArg Nat.cast hrg.symm]
      push_cast; ring
  have hφ_D : ∀ x, φ (D x) = φ x := by
    intro x
    have h1 := hφ_H (D x)
    have h2 : H (D x) = V x := by rw [← Perm.mul_apply, ← hV_eq]
    rw [h2, hφ_V] at h1
    exact (add_right_cancel h1).symm
  -- Define `F2` and `F3`
  have hinv_l : ∀ (π : Perm (Fin g × ZMod m)) x, π⁻¹ (π x) = x := fun π x => by
    rw [← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]
  have hinv_r : ∀ (π : Perm (Fin g × ZMod m)) x, π (π⁻¹ x) = x := fun π x => by
    rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
  let F2 : Perm (Fin g × ZMod m) :=
    { toFun := fun x => if φ x = 0 then V x else H x
      invFun := fun y => if φ y = 1 then V⁻¹ y else H⁻¹ y
      left_inv := fun x => by
        dsimp only
        split_ifs with h1 h2 h3
        · exact hinv_l V x
        · exfalso; rw [hφ_V, h1, zero_add] at h2; exact h2 rfl
        · exfalso; rw [hφ_H] at h3; exact h1 (by linear_combination h3)
        · exact hinv_l H x
      right_inv := fun y => by
        dsimp only
        split_ifs with h1 h2 h3
        · exact hinv_r V y
        · exfalso
          have := hφ_V (V⁻¹ y)
          rw [hinv_r V y, h1] at this
          exact h2 (by linear_combination -this)
        · exfalso
          have := hφ_H (H⁻¹ y)
          rw [hinv_r H y, h3, zero_add] at this
          exact h1 this
        · exact hinv_r H y }
  let F3 : Perm (Fin g × ZMod m) :=
    { toFun := fun x => if φ x = 0 then H x else V x
      invFun := fun y => if φ y = 1 then H⁻¹ y else V⁻¹ y
      left_inv := fun x => by
        dsimp only
        split_ifs with h1 h2 h3
        · exact hinv_l H x
        · exfalso; rw [hφ_H, h1, zero_add] at h2; exact h2 rfl
        · exfalso; rw [hφ_V] at h3; exact h1 (by linear_combination h3)
        · exact hinv_l V x
      right_inv := fun y => by
        dsimp only
        split_ifs with h1 h2 h3
        · exact hinv_r H y
        · exfalso
          have := hφ_H (H⁻¹ y)
          rw [hinv_r H y, h1] at this
          exact h2 (by linear_combination -this)
        · exfalso
          have := hφ_V (V⁻¹ y)
          rw [hinv_r V y, h3, zero_add] at this
          exact h1 this
        · exact hinv_r V y }
  have hφ_F2 : ∀ x, φ (F2 x) = φ x + 1 := fun x => by
    dsimp only [F2, Equiv.coe_fn_mk]; split_ifs
    · exact hφ_V x
    · exact hφ_H x
  have hφ_F3 : ∀ x, φ (F3 x) = φ x + 1 := fun x => by
    dsimp only [F3, Equiv.coe_fn_mk]; split_ifs
    · exact hφ_H x
    · exact hφ_V x
  -- Compute `(F2 ^ q) x` and `(F3 ^ q) x` for `φ x = 0`
  have hφ_Hpow : ∀ (i : ℕ) (x : Fin g × ZMod m), φ ((H ^ i) x) = φ x + (i : ZMod q) := by
    intro i; induction i with
    | zero => intro x; simp
    | succ i ihi => intro x; rw [pow_succ', Perm.mul_apply, hφ_H, ihi]; push_cast; ring
  have hφ_Vpow : ∀ (i : ℕ) (x : Fin g × ZMod m), φ ((V ^ i) x) = φ x + (i : ZMod q) := by
    intro i; induction i with
    | zero => intro x; simp
    | succ i ihi => intro x; rw [pow_succ', Perm.mul_apply, hφ_V, ihi]; push_cast; ring
  have hF2_step : ∀ (i : ℕ), 1 ≤ i → i ≤ q → ∀ x, φ x = 0 →
      (F2 ^ i) x = (H ^ (i - 1)) (V x) := by
    intro i hi
    induction i with
    | zero => omega
    | succ i ihi =>
      intro hiq x hx
      cases i with
      | zero =>
        rw [show 0 + 1 - 1 = 0 by rfl, pow_one, pow_zero, Perm.one_apply]
        dsimp only [F2, Equiv.coe_fn_mk]; rw [if_pos hx]
      | succ i =>
        rw [pow_succ', Perm.mul_apply, ihi (by omega) (by omega) x hx]
        rw [show i + 1 - 1 = i by omega, show i + 1 + 1 - 1 = i + 1 by omega]
        have hne : φ ((H ^ i) (V x)) ≠ 0 := by
          rw [hφ_Hpow, hφ_V, hx, zero_add]
          have : (1 + (i : ZMod q)) = ((i + 1 : ℕ) : ZMod q) := by push_cast; ring
          rw [this, Ne, ZMod.natCast_eq_zero_iff]
          intro hd; have := Nat.le_of_dvd (by omega) hd; omega
        dsimp only [F2, Equiv.coe_fn_mk]
        rw [if_neg hne]
        change H ((H ^ i) (V x)) = (H ^ (i + 1)) (V x)
        rw [pow_succ', Perm.mul_apply]
  have hF3_step : ∀ (i : ℕ), 1 ≤ i → i ≤ q → ∀ x, φ x = 0 →
      (F3 ^ i) x = (V ^ (i - 1)) (H x) := by
    intro i hi
    induction i with
    | zero => omega
    | succ i ihi =>
      intro hiq x hx
      cases i with
      | zero =>
        rw [show 0 + 1 - 1 = 0 by rfl, pow_one, pow_zero, Perm.one_apply]
        dsimp only [F3, Equiv.coe_fn_mk]; rw [if_pos hx]
      | succ i =>
        rw [pow_succ', Perm.mul_apply, ihi (by omega) (by omega) x hx]
        rw [show i + 1 - 1 = i by omega, show i + 1 + 1 - 1 = i + 1 by omega]
        have hne : φ ((V ^ i) (H x)) ≠ 0 := by
          rw [hφ_Vpow, hφ_H, hx, zero_add]
          have : (1 + (i : ZMod q)) = ((i + 1 : ℕ) : ZMod q) := by push_cast; ring
          rw [this, Ne, ZMod.natCast_eq_zero_iff]
          intro hd; have := Nat.le_of_dvd (by omega) hd; omega
        dsimp only [F3, Equiv.coe_fn_mk]
        rw [if_neg hne]
        change V ((V ^ i) (H x)) = (V ^ (i + 1)) (H x)
        rw [pow_succ', Perm.mul_apply]
  have hHq_split : H ^ q = H ^ (q - 1) * H := by
    conv_lhs => rw [show q = (q - 1) + 1 by omega, pow_succ]
  have hF2_q : ∀ x, φ x = 0 → (F2 ^ q) x = ((H ^ q) * D) x := by
    intro x hx
    rw [hF2_step q (by omega) le_rfl x hx, hV_eq, hHq_split, mul_assoc]
    simp only [Perm.mul_apply]
  have hF3_q : ∀ x, φ x = 0 → (F3 ^ q) x = ((H ^ q) * (D ^ (q - 1))) x := by
    intro x hx
    rw [hF3_step q (by omega) le_rfl x hx, hV_eq, hHq_split]
    have hcomm : Commute H D := hHD
    rw [hcomm.mul_pow]
    simp only [Perm.mul_apply]
    have hcomm2 : (D ^ (q - 1)) (H x) = H ((D ^ (q - 1)) x) := by
      have := hcomm.pow_right (q - 1)
      simpa [Perm.mul_apply] using congrArg (fun π : Perm _ => π x) this.symm
    rw [hcomm2]
  -- Analyze `D` on `O_0 = {x | φ x = 0}`
  have hD_step : ∀ (t : ℕ) (ht : t ≤ g) (j : ZMod m),
      (D ^ t) (0, j) = if h : t < g then (⟨t, h⟩, j - (t : ZMod m)) else (0, j + diffM) := by
    intro t
    induction t with
    | zero => intro _ j; rw [dif_pos hg_pos]; ext <;> simp
    | succ t iht =>
      intro ht j
      rw [pow_succ', Perm.mul_apply, iht (by omega) j]
      have hlt : t < g := by omega
      rw [dif_pos hlt]
      simp only [D, H, V, Perm.mul_apply, Perm.inv_def, Equiv.symm_mk, Equiv.coe_fn_mk]
      by_cases h1 : t + 1 < g
      · rw [dif_pos h1, dif_pos h1]; congr 1; push_cast; ring
      · rw [dif_neg h1, dif_neg h1]
        have htg : t + 1 = g := by omega
        congr 1; dsimp [diffM]; rw [← htg]; push_cast; ring
  have hD_g : ∀ j : ZMod m, (D ^ g) (0, j) = (0, j + diffM) := by
    intro j
    have h := hD_step g le_rfl j
    rw [dif_neg (lt_irrefl g)] at h
    exact h
  have hD_g_mul : ∀ (t : ℕ) (j : ZMod m), (D ^ (g * t)) (0, j) = (0, j + (t : ZMod m) * diffM) := by
    intro t
    induction t with
    | zero => intro j; simp
    | succ t iht =>
      intro j
      rw [Nat.mul_succ, add_comm, pow_add, Perm.mul_apply, iht, hD_g]
      congr 1; push_cast; ring
  have hH_pow_apply : ∀ (t : ℕ) (r : Fin g) (j : ZMod m), (H ^ t) (r, j) = (r, j + (t : ZMod m)) := by
    intro t; induction t with
    | zero => intro r j; simp
    | succ t iht =>
      intro r j; rw [pow_succ', Perm.mul_apply, iht]; dsimp only [H, Equiv.coe_fn_mk]; congr 1; push_cast; ring
  -- Find `Tinv : ℕ` such that `(Tinv : ZMod m) * diffM = (q : ZMod m)` (hence `H ^ q = D ^ (g * Tinv)`!)
  let M : ℕ := m / q
  have hqM : q * M = m := Nat.mul_div_cancel' hq_dvd_m
  let T : ℕ := diffM.val / q
  have hqT : q * T = diffM.val := Nat.mul_div_cancel' hq_dvd_diff
  have hcopTM : Nat.Coprime T M := by
    have h1 := Nat.coprime_div_gcd_div_gcd (m := diffM.val) (n := m) hq_pos
    exact h1
  have hM_pos : 0 < M := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hqM; exact hm_pos.ne' hqM.symm)
  have : NeZero M := ⟨hM_pos.ne'⟩
  have hT_unit : IsUnit (T : ZMod M) := (ZMod.isUnit_iff_coprime T M).mpr hcopTM
  let Tinv : ℕ := ((hT_unit.unit⁻¹ : (ZMod M)ˣ) : ZMod M).val
  have hTTinv : ((Tinv * T : ℕ) : ZMod M) = 1 := by
    push_cast
    rw [ZMod.natCast_zmod_val]
    exact Units.inv_mul hT_unit.unit
  have hTinv_diffM : (Tinv : ZMod m) * diffM = (q : ZMod m) := by
    have hdvdM : (M : ℤ) ∣ ((Tinv * T : ℕ) : ℤ) - (1 : ℕ) := by
      have h := (ZMod.intCast_eq_intCast_iff (Tinv * T : ℕ) (1 : ℕ) M).mp (by simpa using hTTinv)
      exact Int.modEq_iff_dvd.mp h.symm
    rcases hdvdM with ⟨k0, hk0⟩
    have hdvd_m : (m : ℤ) ∣ ((Tinv * diffM.val : ℕ) : ℤ) - (q : ℤ) := by
      refine ⟨k0, ?_⟩
      have h1 : (m : ℤ) = (q : ℤ) * (M : ℤ) := by exact_mod_cast hqM.symm
      have h2 : (diffM.val : ℤ) = (q : ℤ) * (T : ℤ) := by exact_mod_cast hqT.symm
      push_cast at hk0 ⊢
      rw [h1, h2]
      calc (Tinv : ℤ) * ((q : ℤ) * (T : ℤ)) - (q : ℤ)
          = (q : ℤ) * ((Tinv : ℤ) * (T : ℤ) - 1) := by ring
        _ = (q : ℤ) * ((M : ℤ) * k0) := by rw [hk0]
        _ = (q : ℤ) * (M : ℤ) * k0 := by ring
    have hcast : (((Tinv * diffM.val : ℕ) : ℤ) : ZMod m) = ((q : ℤ) : ZMod m) := by
      rw [ZMod.intCast_eq_intCast_iff]
      exact Int.modEq_iff_dvd.mpr (by
        rcases hdvd_m with ⟨r0, hr0⟩; exact ⟨-r0, by linear_combination -hr0⟩)
    rw [← ZMod.natCast_zmod_val diffM, ← Nat.cast_mul]
    simpa using hcast
  have hHq_eq_D : H ^ q = D ^ (g * Tinv) := by
    have h0 : ∀ j : ZMod m, (D ^ (g * Tinv)) (0, j) = (H ^ q) (0, j) := by
      intro j
      rw [hD_g_mul, hH_pow_apply, hTinv_diffM]
    -- Extend from `(0, j)` to all `(r, j)` using `D ^ r` and commutativity `H * D = D * H`
    apply Perm.ext
    rintro ⟨r, j⟩
    have h1 : (r, j) = (D ^ r.val) (0, j + (r.val : ZMod m)) := by
      rw [hD_step r.val r.isLt.le, dif_pos r.isLt]; simp
    have hcomm : Commute (H ^ q) (D ^ r.val) := ((show Commute H D from hHD).pow_left q).pow_right r.val
    have hcommD : Commute (D ^ (g * Tinv)) (D ^ r.val) := Commute.pow_pow_self D _ _
    calc (H ^ q) (r, j) = (H ^ q) ((D ^ r.val) (0, j + (r.val : ZMod m))) := by rw [← h1]
      _ = (D ^ r.val) ((H ^ q) (0, j + (r.val : ZMod m))) := by
          rw [← Perm.mul_apply, hcomm.eq, Perm.mul_apply]
      _ = (D ^ r.val) ((D ^ (g * Tinv)) (0, j + (r.val : ZMod m))) := by rw [h0]
      _ = (D ^ (g * Tinv)) ((D ^ r.val) (0, j + (r.val : ZMod m))) := by
          rw [← Perm.mul_apply, ← hcommD.eq, Perm.mul_apply]
      _ = (D ^ (g * Tinv)) (r, j) := by rw [← h1]
  -- `D` generates the whole orbit `O_0 = {x | φ x = 0}`, with period `g * M`
  have hD_order : D ^ (g * M) = 1 := by
    have h0 : ∀ j : ZMod m, (D ^ (g * M)) (0, j) = (0, j) := by
      intro j
      rw [hD_g_mul]
      congr 1
      have hzero : (M : ZMod m) * diffM = 0 := by
        rw [← ZMod.natCast_zmod_val diffM, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
        rw [← hqT, show M * (q * T) = (q * M) * T by ring, hqM]
        exact dvd_mul_right m T
      rw [hzero, add_zero]
    apply Perm.ext
    rintro ⟨r, j⟩
    have h1 : (r, j) = (D ^ r.val) (0, j + (r.val : ZMod m)) := by
      rw [hD_step r.val r.isLt.le, dif_pos r.isLt]; simp
    have hcomm : Commute (D ^ (g * M)) (D ^ r.val) := Commute.pow_pow_self D _ _
    calc (D ^ (g * M)) (r, j) = (D ^ (g * M)) ((D ^ r.val) (0, j + (r.val : ZMod m))) := by rw [← h1]
      _ = (D ^ r.val) ((D ^ (g * M)) (0, j + (r.val : ZMod m))) := by
          rw [← Perm.mul_apply, hcomm.eq, Perm.mul_apply]
      _ = (D ^ r.val) (0, j + (r.val : ZMod m)) := by rw [h0]
      _ = (r, j) := h1.symm
      _ = (1 : Perm (Fin g × ZMod m)) (r, j) := rfl
  have hD_trans_O0 : ∀ x : Fin g × ZMod m, φ x = 0 → ∃ s : ℕ, (D ^ s) (0, 0) = x := by
    rintro ⟨r, j⟩ hφ0
    have hq_div : q ∣ (j + (r.val : ZMod m)).val := by
      rw [← ZMod.natCast_eq_zero_iff]
      have hcast : ((j + (r.val : ZMod m)).val : ZMod q) =
          ZMod.castHom hq_dvd_m (ZMod q) (j + (r.val : ZMod m)) := by
        conv_rhs => rw [← ZMod.natCast_zmod_val (j + (r.val : ZMod m))]
        rw [map_natCast]
      rw [hcast, map_add, map_natCast, add_comm]
      exact hφ0
    let y : ℕ := (j + (r.val : ZMod m)).val / q
    have hqy : q * y = (j + (r.val : ZMod m)).val := Nat.mul_div_cancel' hq_div
    refine ⟨r.val + g * (Tinv * y), ?_⟩
    rw [pow_add, Perm.mul_apply, hD_g_mul, zero_add]
    have hval : ((Tinv * y : ℕ) : ZMod m) * diffM = j + (r.val : ZMod m) := by
      calc ((Tinv * y : ℕ) : ZMod m) * diffM
          = (y : ZMod m) * ((Tinv : ZMod m) * diffM) := by push_cast; ring
        _ = (y : ZMod m) * (q : ZMod m) := by rw [hTinv_diffM]
        _ = ((q * y : ℕ) : ZMod m) := by push_cast; ring
        _ = (((j + (r.val : ZMod m)).val : ℕ) : ZMod m) := by rw [hqy]
        _ = j + (r.val : ZMod m) := ZMod.natCast_zmod_val _
    rw [hval, hD_step r.val r.isLt.le, dif_pos r.isLt]
    simp
  -- General helper: if `F` shifts `φ` by `+1` and `(F ^ q) x = (D ^ step) x` on `O_0` with
  -- `Nat.Coprime step (g * M)`, then `F` is transitive on `Fin g × ZMod m`!
  have htrans_of_return :
      ∀ (F : Perm (Fin g × ZMod m)) (step : ℕ),
        (∀ x, φ (F x) = φ x + 1) →
        (∀ x, φ x = 0 → (F ^ q) x = (D ^ step) x) →
        Nat.Coprime step (g * M) →
        ∀ z, ∃ r : ℕ, (F ^ r) (0, 0) = z := by
    intro F step hφF hFq hcop z
    have hFq_pow : ∀ (t : ℕ) (x : Fin g × ZMod m), φ x = 0 → (F ^ (q * t)) x = (D ^ (step * t)) x := by
      intro t
      induction t with
      | zero => intro x _; simp
      | succ t iht =>
        intro x hx
        have hφDpow : φ ((D ^ (step * t)) x) = 0 := by
          clear iht
          induction (step * t) with
          | zero => simpa using hx
          | succ s ihs => rw [pow_succ', Perm.mul_apply, hφ_D, ihs]
        calc (F ^ (q * (t + 1))) x
            = (F ^ q) ((F ^ (q * t)) x) := by rw [Nat.mul_succ, add_comm, pow_add, Perm.mul_apply]
          _ = (F ^ q) ((D ^ (step * t)) x) := by rw [iht x hx]
          _ = (D ^ step) ((D ^ (step * t)) x) := hFq _ hφDpow
          _ = (D ^ (step * (t + 1))) x := by rw [Nat.mul_succ, add_comm, pow_add, Perm.mul_apply]
    -- Pull `z` back to `O_0` via `F⁻¹`
    have hφFinv : ∀ y, φ (F⁻¹ y) = φ y - 1 := fun y => by
      have := hφF (F⁻¹ y); rw [hinv_r F y] at this; exact eq_sub_of_add_eq this.symm
    have hφFinv_pow : ∀ (t : ℕ) (y : Fin g × ZMod m), φ ((F⁻¹ ^ t) y) = φ y - (t : ZMod q) := by
      intro t; induction t with
      | zero => intro y; simp
      | succ t iht => intro y; rw [pow_succ', Perm.mul_apply, hφFinv, iht]; push_cast; ring
    let r0 : ℕ := (φ z).val
    let y : Fin g × ZMod m := (F⁻¹ ^ r0) z
    have hφy : φ y = 0 := by
      dsimp only [y]; rw [hφFinv_pow, ZMod.natCast_zmod_val, sub_self]
    obtain ⟨s0, hs0⟩ := hD_trans_O0 y hφy
    -- Solve `step * t ≡ s0 (mod g * M)`
    have : NeZero (g * M) := ⟨(Nat.mul_pos hg_pos hM_pos).ne'⟩
    have hsu : IsUnit (step : ZMod (g * M)) := (ZMod.isUnit_iff_coprime step (g * M)).mpr hcop
    let t0 : ℕ := (((s0 : ZMod (g * M)) * (hsu.unit⁻¹ : (ZMod (g * M))ˣ)) : ZMod (g * M)).val
    have hst : (step * t0 : ℕ) ≡ s0 [MOD g * M] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      push_cast; rw [ZMod.natCast_zmod_val]
      have hmul_inv : (step : ZMod (g * M)) * (hsu.unit⁻¹ : (ZMod (g * M))ˣ) = 1 := by
        conv_lhs => left; rw [← hsu.unit_spec]
        exact Units.mul_inv hsu.unit
      rw [mul_left_comm, hmul_inv, mul_one]
    have hD_eq : (D ^ (step * t0)) (0, 0) = (D ^ s0) (0, 0) := by
      have hpow_mod : ∀ u : ℕ, D ^ u = D ^ (u % (g * M)) := fun u => by
        conv_lhs => rw [← Nat.div_add_mod u (g * M)]
        rw [pow_add, pow_mul, hD_order, one_pow, one_mul]
      rw [hpow_mod (step * t0), hpow_mod s0, hst]
    refine ⟨r0 + q * t0, ?_⟩
    have hφ0 : φ (0, 0) = 0 := by simp [φ]
    rw [pow_add, Perm.mul_apply, hFq_pow t0 (0, 0) hφ0, hD_eq, hs0]
    dsimp only [y]
    rw [← Perm.mul_apply, inv_pow, mul_inv_cancel, Perm.one_apply]
  -- Check coprimality of `g * Tinv + 1` and `g * Tinv + (q - 1)` with `g * M` (which divides `n = p ^ a`!)
  have hgM_dvd_n : g * M ∣ p ^ a := by
    have : g * M ∣ g * m := Nat.mul_dvd_mul_left g (Nat.div_dvd_of_dvd hq_dvd_m)
    rwa [hgm] at this
  have hcop_of_ndvd : ∀ x : ℕ, ¬ p ∣ x → Nat.Coprime x (g * M) := fun x hnd =>
    Nat.Coprime.coprime_dvd_right hgM_dvd_n
      ((Nat.coprime_pow_right_iff (by omega : 0 < a) x p).mpr ((Nat.Prime.coprime_iff_not_dvd hp).mpr hnd).symm)
  have hF2_trans : ∀ z, ∃ r : ℕ, (F2 ^ r) (0, 0) = z := by
    apply htrans_of_return F2 (g * Tinv + 1) hφ_F2
    · intro x hx
      rw [hF2_q x hx, hHq_eq_D, ← pow_succ]
    · apply hcop_of_ndvd
      intro hd
      have h1 : p ∣ 1 := (Nat.dvd_add_right (dvd_mul_of_dvd_left hp_dvd_g Tinv)).mp hd
      exact hp.not_dvd_one h1
  have hF3_trans : ∀ z, ∃ r : ℕ, (F3 ^ r) (0, 0) = z := by
    apply htrans_of_return F3 (g * Tinv + (q - 1)) hφ_F3
    · intro x hx
      rw [hF3_q x hx, hHq_eq_D, ← pow_add]
    · apply hcop_of_ndvd
      intro hd
      have hq1 : p ∣ g * Tinv + q := dvd_add (dvd_mul_of_dvd_left hp_dvd_g Tinv) hp_dvd_q
      have hsub : g * Tinv + q = (g * Tinv + (q - 1)) + 1 := by omega
      rw [hsub] at hq1
      have h1 : p ∣ 1 := (Nat.dvd_add_right hd).mp hq1
      exact hp.not_dvd_one h1
  -- Conjugate `F1, F2, F3` to `Perm (ZMod n)` via `coord`
  let f1 : Perm (ZMod n) := coord.symm.trans (F1.trans coord)
  let f2 : Perm (ZMod n) := coord.symm.trans (F2.trans coord)
  let f3 : Perm (ZMod n) := coord.symm.trans (F3.trans coord)
  have h0_coord : coord (0, 0) = 0 := by
    simp [coord, coordFun, W]
  have hconj_pow : ∀ (F : Perm (Fin g × ZMod m)) (r : ℕ),
      ((coord.symm.trans (F.trans coord)) ^ r) 0 = coord ((F ^ r) (0, 0)) := by
    intro F r
    induction r with
    | zero => simp [h0_coord]
    | succ r ihr =>
      rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ihr]
      simp [Equiv.trans_apply]
  have hw_mem : ∀ r : Fin g, wStep r ∈ ({d, u, v} : Finset (ZMod n)) := fun r => by
    dsimp [wStep]; split_ifs <;> simp
  have ht_mem : ∀ r : Fin g, tStep r ∈ ({d, u, v} : Finset (ZMod n)) := fun r => by
    dsimp [tStep]; split_ifs <;> simp
  have hd_ne_u : d ≠ u := fun h => by
    have : p ∣ u.val := by
      have h1 := congrArg (ZMod.castHom hp_dvd_n (ZMod p)) h
      simp only [d, map_mul, map_natCast, (ZMod.natCast_eq_zero_iff g p).mpr hp_dvd_g, zero_mul] at h1
      rw [← ZMod.natCast_zmod_val u, map_natCast] at h1
      exact (ZMod.natCast_eq_zero_iff u.val p).mp h1.symm
    exact (Nat.Prime.coprime_iff_not_dvd hp).mp hu_cop.symm this
  have hd_ne_v : d ≠ v := fun h => by
    have hv_u : IsUnit v := by
      rw [isUnit_zmod_pow_iff hp ha1]
      intro hdv
      have h1 : ZMod.castHom hp_dvd_n (ZMod p) v = 0 := by
        rw [← ZMod.natCast_zmod_val v, map_natCast, ZMod.natCast_eq_zero_iff]; exact hdv
      simp only [v, map_add, map_mul, map_natCast, (ZMod.natCast_eq_zero_iff g p).mpr hp_dvd_g,
        zero_mul, add_zero] at h1
      rw [← ZMod.natCast_zmod_val u, map_natCast, ZMod.natCast_eq_zero_iff] at h1
      exact (Nat.Prime.coprime_iff_not_dvd hp).mp hu_cop.symm h1
    have hd_nu : ¬ IsUnit d := by
      rw [isUnit_zmod_pow_iff hp ha1, not_not]
      have h1 : ZMod.castHom hp_dvd_n (ZMod p) d = 0 := by
        simp only [d, map_mul, map_natCast, (ZMod.natCast_eq_zero_iff g p).mpr hp_dvd_g, zero_mul]
      rwa [← ZMod.natCast_zmod_val d, map_natCast, ZMod.natCast_eq_zero_iff] at h1
    exact hd_nu (h ▸ hv_u)
  have hu_ne_v : u ≠ v := fun h => by
    have hgs0 : (g : ZMod n) * s = 0 := by
      have : u + 0 = u + (g : ZMod n) * s := by simpa [v] using h
      exact (add_left_cancel this).symm
    have hg0 : (g : ZMod n) = 0 := hs.mul_right_cancel (by simpa using hgs0)
    have hdvd : n ∣ g := (ZMod.natCast_eq_zero_iff g n).mp hg0
    have hle : n ≤ g := Nat.le_of_dvd hg_pos hdvd
    have hlt : g < n := Nat.pow_lt_pow_right hp.one_lt hba
    omega
  refine ⟨f1, f2, f3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    have hx : f1 x = x + tStep (coord.symm x).1 := by
      simp only [f1, Equiv.trans_apply, hcoord_F1, Equiv.apply_symm_apply]
    rw [hx, add_sub_cancel_left]; exact ht_mem _
  · intro x
    have hx : f2 x = if φ (coord.symm x) = 0 then x + wStep (coord.symm x).1 else x + d := by
      simp only [f2, Equiv.trans_apply, F2, Equiv.coe_fn_mk]
      split_ifs <;> simp [hcoord_V, hcoord_H]
    rw [hx]; split_ifs
    · rw [add_sub_cancel_left]; exact hw_mem _
    · rw [add_sub_cancel_left]; simp
  · intro x
    have hx : f3 x = if φ (coord.symm x) = 0 then x + d else x + wStep (coord.symm x).1 := by
      simp only [f3, Equiv.trans_apply, F3, Equiv.coe_fn_mk]
      split_ifs <;> simp [hcoord_V, hcoord_H]
    rw [hx]; split_ifs
    · rw [add_sub_cancel_left]; simp
    · rw [add_sub_cancel_left]; exact hw_mem _
  · intro x
    have h1 : f1 x = x + tStep (coord.symm x).1 := by
      simp only [f1, Equiv.trans_apply, hcoord_F1, Equiv.apply_symm_apply]
    have h2 : f2 x = if φ (coord.symm x) = 0 then x + wStep (coord.symm x).1 else x + d := by
      simp only [f2, Equiv.trans_apply, F2, Equiv.coe_fn_mk]
      split_ifs <;> simp [hcoord_V, hcoord_H]
    have h3 : f3 x = if φ (coord.symm x) = 0 then x + d else x + wStep (coord.symm x).1 := by
      simp only [f3, Equiv.trans_apply, F3, Equiv.coe_fn_mk]
      split_ifs <;> simp [hcoord_V, hcoord_H]
    have htw_ne : tStep (coord.symm x).1 ≠ wStep (coord.symm x).1 := by
      dsimp [tStep, wStep]; split_ifs
      · exact hu_ne_v
      · exact hu_ne_v.symm
    have htd_ne : tStep (coord.symm x).1 ≠ d := by
      dsimp [tStep]; split_ifs
      · exact hd_ne_u.symm
      · exact hd_ne_v.symm
    have hwd_ne : wStep (coord.symm x).1 ≠ d := by
      dsimp [wStep]; split_ifs
      · exact hd_ne_v.symm
      · exact hd_ne_u.symm
    rw [h1, h2, h3]
    split_ifs
    · exact ⟨fun h => htw_ne (add_left_cancel h), fun h => htd_ne (add_left_cancel h),
        fun h => hwd_ne (add_left_cancel h)⟩
    · exact ⟨fun h => htd_ne (add_left_cancel h), fun h => htw_ne (add_left_cancel h),
        fun h => hwd_ne.symm (add_left_cancel h)⟩
  · intro z
    obtain ⟨r, hr⟩ := hF1_trans (coord.symm z)
    exact ⟨r, by rw [hconj_pow, hr, Equiv.apply_symm_apply]⟩
  · intro z
    obtain ⟨r, hr⟩ := hF2_trans (coord.symm z)
    exact ⟨r, by rw [hconj_pow, hr, Equiv.apply_symm_apply]⟩
  · intro z
    obtain ⟨r, hr⟩ := hF3_trans (coord.symm z)
    exact ⟨r, by rw [hconj_pow, hr, Equiv.apply_symm_apply]⟩

-- ============================================================================
-- Section 3: Assembly of H1 for all odd composite prime powers
-- ============================================================================

/-- Every element `x : ZMod (p ^ a)` with `Nat.gcd x.val (p ^ a) = p ^ b` (`1 ≤ b < a`) can be
written as `(p ^ b : ZMod (p ^ a)) * c` for a unit `c`. -/
private lemma eq_pow_mul_unit_of_gcd {p a b : ℕ} (hp : p.Prime) (hb : b < a)
    {x : ZMod (p ^ a)} (hg : Nat.gcd x.val (p ^ a) = p ^ b) :
    ∃ c : ZMod (p ^ a), IsUnit c ∧ x = (p ^ b : ZMod (p ^ a)) * c := by
  have : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
  have hdvd : p ^ b ∣ x.val := hg ▸ Nat.gcd_dvd_left x.val (p ^ a)
  let cNat : ℕ := x.val / p ^ b
  have hmul : p ^ b * cNat = x.val := Nat.mul_div_cancel' hdvd
  have hndvd : ¬ p ∣ cNat := by
    intro hpc
    have hpb1 : p ^ (b + 1) ∣ x.val := by
      rcases hpc with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      rw [← hmul, hq, pow_succ]; ring
    have hpb1_n : p ^ (b + 1) ∣ p ^ a := Nat.pow_dvd_pow p (by omega)
    have hle : p ^ (b + 1) ≤ p ^ b :=
      Nat.le_of_dvd (pow_pos hp.pos b) (hg ▸ Nat.dvd_gcd hpb1 hpb1_n)
    have hlt : p ^ b < p ^ (b + 1) := Nat.pow_lt_pow_right hp.one_lt (by omega)
    omega
  refine ⟨(cNat : ZMod (p ^ a)), ?_, ?_⟩
  · rw [ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff (by omega), Nat.coprime_comm,
      Nat.Prime.coprime_iff_not_dvd hp]
    exact hndvd
  · rw [← Nat.cast_pow, ← Nat.cast_mul, hmul, ZMod.natCast_zmod_val]

/-- Count of elements in a tournament set `S ⊆ ZMod (p ^ a)` having `gcd(x.val, p ^ a) = p ^ b`. -/
private lemma card_nonunits_level {p a b t : ℕ} (hp : p.Prime) (hp_eq : p = 2 * t + 1)
    (_hb1 : 1 ≤ b) (hba : b < a)
    {S : Finset (ZMod (p ^ a))} (hzero : 0 ∉ S)
    (hskew : ∀ d : ZMod (p ^ a), d ≠ 0 → (d ∈ S ↔ -d ∉ S)) :
    (S.filter (fun x => Nat.gcd x.val (p ^ a) = p ^ b)).card = t * p ^ (a - b - 1) := by
  have : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
  let A : Finset (ZMod (p ^ a)) := Finset.univ.filter (fun x => Nat.gcd x.val (p ^ a) = p ^ b)
  let A_in := S.filter (fun x => Nat.gcd x.val (p ^ a) = p ^ b)
  let A_out := A \ A_in
  have hneg_gcd : ∀ x : ZMod (p ^ a), Nat.gcd (-x).val (p ^ a) = Nat.gcd x.val (p ^ a) := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · have hx_pos : 0 < x.val := Nat.pos_of_ne_zero (fun h0 => hx (by
        rw [← ZMod.natCast_zmod_val x, h0, Nat.cast_zero]))
      have hx_lt : x.val < p ^ a := ZMod.val_lt x
      have hneg_val : (-x).val = p ^ a - x.val := by
        have hlt : p ^ a - x.val < p ^ a := Nat.sub_lt (pow_pos hp.pos a) hx_pos
        have hcast : ((p ^ a - x.val : ℕ) : ZMod (p ^ a)) = -x := by
          apply eq_neg_of_add_eq_zero_left
          conv_lhs => rhs; rw [← ZMod.natCast_zmod_val x]
          rw [← Nat.cast_add, Nat.sub_add_cancel hx_lt.le, ZMod.natCast_self]
        rw [← hcast, ZMod.val_natCast_of_lt hlt]
      rw [hneg_val]
      apply Nat.dvd_antisymm
      · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
        have h1 : Nat.gcd (p ^ a - x.val) (p ^ a) ∣ p ^ a - x.val := Nat.gcd_dvd_left _ _
        have h2 : Nat.gcd (p ^ a - x.val) (p ^ a) ∣ p ^ a := Nat.gcd_dvd_right _ _
        have h3 : p ^ a = (p ^ a - x.val) + x.val := (Nat.sub_add_cancel hx_lt.le).symm
        exact (Nat.dvd_add_right h1).mp (h3 ▸ h2)
      · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
        exact Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  have hneg_bij : A_in.card = A_out.card := by
    refine Finset.card_bij (fun x _ => -x) ?_ ?_ ?_
    · intro x hx
      have hxS : x ∈ S := (Finset.mem_filter.mp hx).1
      have hxg : Nat.gcd x.val (p ^ a) = p ^ b := (Finset.mem_filter.mp hx).2
      have hxne : x ≠ 0 := fun h0 => hzero (h0 ▸ hxS)
      rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, by rw [hneg_gcd, hxg]⟩, fun h => ?_⟩
      exact (hskew x hxne).mp hxS h.1
    · intro x _ y _ hxy; exact neg_inj.mp hxy
    · intro y hy
      rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at hy
      have hyne : y ≠ 0 := by
        intro h0
        have : Nat.gcd (0 : ZMod (p ^ a)).val (p ^ a) = p ^ a := by simp
        rw [h0, this] at hy
        have hlt : p ^ b < p ^ a := Nat.pow_lt_pow_right hp.one_lt hba
        omega
      have hnyS : -y ∈ S := by
        by_contra hnot
        have hyS : y ∈ S := (hskew y hyne).mpr hnot
        exact hy.2 ⟨hyS, hy.1.2⟩
      refine ⟨-y, Finset.mem_filter.mpr ⟨hnyS, by rw [hneg_gcd, hy.1.2]⟩, neg_neg y⟩
  have hsub : A_in ⊆ A := fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
  have hsum : 2 * A_in.card = A.card := by
    have hdis : Disjoint A_out A_in := disjoint_sdiff_self_left
    have hun : A_out ∪ A_in = A := Finset.sdiff_union_of_subset hsub
    have hc := Finset.card_union_of_disjoint hdis
    rw [hun] at hc
    omega
  -- Compute `A.card = Nat.totient (p ^ (a - b)) = (p - 1) * p ^ (a - b - 1)`
  have hA_card : A.card = Nat.totient (p ^ (a - b)) := by
    let m := p ^ (a - b)
    have hgm : p ^ b * m = p ^ a := by dsimp [m]; rw [← pow_add]; congr 1; omega
    have hm_pos : 0 < m := pow_pos hp.pos (a - b)
    have : NeZero m := ⟨hm_pos.ne'⟩
    rw [Nat.totient_eq_card_coprime]
    refine Finset.card_bij (fun x _ => x.val / p ^ b) ?_ ?_ ?_
    · intro x hx
      have hxg : Nat.gcd x.val (p ^ a) = p ^ b := (Finset.mem_filter.mp hx).2
      have hdiv : p ^ b ∣ x.val := hxg ▸ Nat.gcd_dvd_left _ _
      have hlt : x.val / p ^ b < m := by
        have hxlt : x.val < p ^ b * m := lt_of_lt_of_eq (ZMod.val_lt x) hgm.symm
        exact Nat.div_lt_of_lt_mul hxlt
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨hlt, ?_⟩
      have hcop := Nat.coprime_div_gcd_div_gcd (m := x.val) (n := p ^ a) (by rw [hxg]; exact pow_pos hp.pos b)
      rw [hxg] at hcop
      have hdivm : p ^ a / p ^ b = m := by rw [← hgm, Nat.mul_div_cancel_left _ (pow_pos hp.pos b)]
      rw [hdivm] at hcop
      exact hcop.symm
    · intro x hx y hy hxy
      have hxdiv : p ^ b ∣ x.val := (Finset.mem_filter.mp hx).2 ▸ Nat.gcd_dvd_left _ _
      have hydiv : p ^ b ∣ y.val := (Finset.mem_filter.mp hy).2 ▸ Nat.gcd_dvd_left _ _
      have hveq : x.val = y.val := by
        rw [← Nat.mul_div_cancel' hxdiv, ← Nat.mul_div_cancel' hydiv, hxy]
      exact ZMod.val_injective (p ^ a) hveq
    · intro c hc
      rw [Finset.mem_filter, Finset.mem_range] at hc
      have hlt : p ^ b * c < p ^ a := by
        rw [← hgm]; exact Nat.mul_lt_mul_of_pos_left hc.1 (pow_pos hp.pos b)
      refine ⟨((p ^ b * c : ℕ) : ZMod (p ^ a)), ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [ZMod.val_natCast_of_lt hlt, ← hgm, Nat.gcd_mul_left, hc.2.symm.gcd_eq_one, mul_one]
      · rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_cancel_left _ (pow_pos hp.pos b)]
  rw [Nat.totient_prime_pow hp (by omega : 0 < a - b)] at hA_card
  have h2t : p - 1 = 2 * t := by omega
  rw [h2t] at hA_card
  have : 2 * A_in.card = 2 * (t * p ^ (a - b - 1)) := by
    rw [hsum, hA_card]; ring
  change A_in.card = t * p ^ (a - b - 1)
  omega

/-- Main proof of `H1` inside namespace `OMA.MO97194H1`. -/
theorem solution_aux : OMA.R_mo_97194_R1_H1_R1.H1 := by
  intro k h9 hnotp hpp S hScard hzero hskew
  rw [isPrimePow_nat_iff] at hpp
  obtain ⟨p, a, hp, ha_pos, hpa⟩ := hpp
  have ha2 : 2 ≤ a := by
    by_contra hlt
    have ha1 : a = 1 := by omega
    rw [ha1, pow_one] at hpa
    exact hnotp (hpa ▸ hp)
  have hp_odd : Odd p := by
    by_contra hev
    rw [Nat.not_odd_iff_even] at hev
    have h2n : Even (2 * k + 1) := by
      rw [← hpa]
      exact hev.pow_of_ne_zero (by omega)
    rcases h2n with ⟨r, hr⟩
    omega
  obtain ⟨t, ht_eq⟩ := hp_odd
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ht1 : 1 ≤ t := by omega
  have hp_eq : p = 2 * t + 1 := by omega
  suffices hmain : ∀ {N : ℕ}, N = p ^ a → ∀ (S' : Finset (ZMod N)),
      0 ∉ S' → (∀ d : ZMod N, d ≠ 0 → (d ∈ S' ↔ -d ∉ S')) →
      ∃ R ⊆ S', (∀ d ∈ S', d ∉ R → IsUnit d) ∧
        ∃ f : R → Perm (ZMod N), (∀ i x, f i x - x ∈ R) ∧
          (∀ i j x, i ≠ j → f i x ≠ f j x) ∧ ∀ i z, ∃ m : ℕ, (f i ^ m) 0 = z by
    exact hmain hpa.symm S hzero hskew
  clear S hScard hzero hskew h9 hnotp hpa k
  rintro _ rfl S hzero hskew
  have ha1 : 1 ≤ a := by omega
  have : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  let m := a - 2
  have ham : a = m + 2 := by omega
  have hp_dvd_pa : p ∣ p ^ a := dvd_pow_self p (by omega : a ≠ 0)
  -- Encode `w : Fin (m + 1) → Fin p` as `1 + ∑ i, w i * p ^ (i + 1)` in `ZMod (p ^ a)`
  let encodeNat (w : Fin (m + 1) → Fin p) : ℕ :=
    1 + ∑ i : Fin (m + 1), (w i).val * p ^ (i.val + 1)
  have henc_lt : ∀ w, encodeNat w < p ^ a := by
    intro w
    have hsum : ∀ (r : ℕ) (f : Fin r → Fin p),
        1 + ∑ i : Fin r, (f i).val * p ^ (i.val + 1) < p ^ (r + 1) := by
      intro r
      induction r with
      | zero => intro f; simp; omega
      | succ r ihr =>
        intro f
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        have h1 := ihr (fun i => f i.castSucc)
        have h2 : (f (Fin.last r)).val ≤ p - 1 := Nat.le_sub_one_of_lt (f (Fin.last r)).isLt
        have h3 : (f (Fin.last r)).val * p ^ (r + 1) ≤ (p - 1) * p ^ (r + 1) :=
          Nat.mul_le_mul_right _ h2
        have h4 : p ^ (r + 1) + (p - 1) * p ^ (r + 1) = p ^ (r + 1 + 1) := by
          calc p ^ (r + 1) + (p - 1) * p ^ (r + 1)
              = (p - 1 + 1) * p ^ (r + 1) := by rw [add_comm, ← add_one_mul]
            _ = p * p ^ (r + 1) := by rw [Nat.sub_add_cancel hp.one_le]
            _ = p ^ (r + 1 + 1) := (pow_succ' p (r + 1)).symm
        omega
    rw [ham]
    exact hsum (m + 1) w
  let encode (w : Fin (m + 1) → Fin p) : ZMod (p ^ a) := (encodeNat w : ZMod (p ^ a))
  have henc_mod_p : ∀ w, ZMod.castHom hp_dvd_pa (ZMod p) (encode w) = 1 := by
    intro w
    dsimp only [encode, encodeNat]
    rw [map_natCast, Nat.cast_add, Nat.cast_one, Nat.cast_sum]
    suffices h0 : ∑ i : Fin (m + 1), (((w i).val * p ^ (i.val + 1) : ℕ) : ZMod p) = 0 by
      rw [h0, add_zero]
    apply Finset.sum_eq_zero
    intro i _
    push_cast
    rw [pow_succ, ZMod.natCast_self, mul_zero, mul_zero]
  have henc_unit : ∀ w, IsUnit (encode w) := by
    intro w
    rw [isUnit_zmod_pow_iff hp ha1]
    intro hdv
    have h1 := henc_mod_p w
    rw [← ZMod.natCast_zmod_val (encode w), map_natCast,
      (ZMod.natCast_eq_zero_iff _ p).mpr hdv] at h1
    exact zero_ne_one h1
  have henc_ne_zero : ∀ w, encode w ≠ 0 := fun w h0 => by
    have h1 := henc_mod_p w
    rw [h0, map_zero] at h1
    exact zero_ne_one h1
  have henc_inj : Function.Injective encode := by
    intro w1 w2 h
    have hnat : encodeNat w1 = encodeNat w2 := by
      have h1 := congrArg ZMod.val h
      rwa [ZMod.val_natCast_of_lt (henc_lt w1), ZMod.val_natCast_of_lt (henc_lt w2)] at h1
    by_contra hne
    have hex : ∃ i : Fin (m + 1), w1 i ≠ w2 i := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    let Sdiff := Finset.univ.filter (fun i : Fin (m + 1) => w1 i ≠ w2 i)
    have hSdiff : Sdiff.Nonempty := by
      obtain ⟨i, hi⟩ := hex; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    let d := Sdiff.min' hSdiff
    have hd_ne : w1 d ≠ w2 d := (Finset.mem_filter.mp (Finset.min'_mem Sdiff hSdiff)).2
    have hd_min : ∀ j : Fin (m + 1), j < d → w1 j = w2 j := fun j hj => by
      by_contra hne'
      have hle := Finset.min'_le Sdiff j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne'⟩)
      exact not_le_of_gt hj hle
    -- Reduce `encodeNat w1 = encodeNat w2` modulo `p ^ (d.val + 2)`
    have hdiv_mod : ∀ w : Fin (m + 1) → Fin p,
        (encodeNat w / p ^ (d.val + 1)) % p = (w d).val := by
      intro w
      have hsplit : encodeNat w =
          (1 + ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => i < d), (w i).val * p ^ (i.val + 1)) +
          (w d).val * p ^ (d.val + 1) +
          (∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => d < i), (w i).val * p ^ (i.val - d.val - 1)) *
            p ^ (d.val + 2) := by
        dsimp only [encodeNat]
        have hpart : (Finset.univ : Finset (Fin (m + 1))) =
            Finset.univ.filter (· < d) ∪ {d} ∪ Finset.univ.filter (d < ·) := by
          ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
            true_and, true_iff]
          rcases lt_trichotomy i d with h | h | h <;> tauto
        have hdis1 : Disjoint (Finset.univ.filter (fun i : Fin (m + 1) => i < d)) {d} := by
          simp [Finset.disjoint_singleton_right]
        have hdis2 : Disjoint (Finset.univ.filter (fun i : Fin (m + 1) => i < d) ∪ {d})
            (Finset.univ.filter (fun i : Fin (m + 1) => d < i)) := by
          rw [Finset.disjoint_left]
          intro i hi1 hi2
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton, Finset.mem_univ,
            true_and] at hi1 hi2
          rcases hi1 with h1 | rfl
          · exact lt_asymm h1 hi2
          · exact lt_irrefl _ hi2
        conv_lhs => rw [hpart, Finset.sum_union hdis2, Finset.sum_union hdis1, Finset.sum_singleton]
        rw [Finset.sum_mul]
        have htail : ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => d < i), (w i).val * p ^ (i.val + 1) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => d < i),
              (w i).val * p ^ (i.val - d.val - 1) * p ^ (d.val + 2) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hdi : d.val < i.val := (Finset.mem_filter.mp hi).2
          rw [mul_assoc, ← pow_add]; congr 2; omega
        rw [htail]; ring
      have hlow_lt : 1 + ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => i < d),
          (w i).val * p ^ (i.val + 1) < p ^ (d.val + 1) := by
        have hbij : ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => i < d),
            (w i).val * p ^ (i.val + 1) =
            ∑ j : Fin d.val, (w ⟨j.val, by omega⟩).val * p ^ (j.val + 1) := by
          refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro i1 _ i2 _ he; exact Fin.ext (congrArg (@Fin.val d.val) he)
          · intro j _; exact ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩
          · intro _ _; rfl
        rw [hbij]
        have hsum : ∀ (r : ℕ) (f : Fin r → Fin p),
            1 + ∑ i : Fin r, (f i).val * p ^ (i.val + 1) < p ^ (r + 1) := by
          intro r; induction r with
          | zero => intro _; simp; omega
          | succ r ihr =>
            intro f; rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
            have h1 := ihr (fun i => f i.castSucc)
            have h2 : (f (Fin.last r)).val * p ^ (r + 1) ≤ (p - 1) * p ^ (r + 1) :=
              Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt (f (Fin.last r)).isLt)
            have h4 : p ^ (r + 1) + (p - 1) * p ^ (r + 1) = p ^ (r + 1 + 1) := by
              calc p ^ (r + 1) + (p - 1) * p ^ (r + 1)
                  = (p - 1 + 1) * p ^ (r + 1) := by rw [add_comm, ← add_one_mul]
                _ = p * p ^ (r + 1) := by rw [Nat.sub_add_cancel hp.one_le]
                _ = p ^ (r + 1 + 1) := (pow_succ' p (r + 1)).symm
            omega
        exact hsum d.val (fun j => w ⟨j.val, by omega⟩)
      let L := 1 + ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => i < d), (w i).val * p ^ (i.val + 1)
      let H := ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => d < i), (w i).val * p ^ (i.val - d.val - 1)
      have heq' : encodeNat w = L + ((w d).val + H * p) * p ^ (d.val + 1) := by
        dsimp only [L, H]; rw [hsplit, pow_succ]; ring
      rw [heq', Nat.add_mul_div_right _ _ (pow_pos hp.pos _), Nat.div_eq_of_lt hlow_lt, zero_add,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (w d).isLt]
    have hw_eq : (w1 d).val = (w2 d).val := by
      rw [← hdiv_mod w1, ← hdiv_mod w2, hnat]
    exact hd_ne (Fin.ext hw_eq)
  -- Define `col` and `pick` in `S`
  let col (w : Fin (m + 1) → Fin p) : Bool := decide (encode w ∈ S)
  let pick (w : Fin (m + 1) → Fin p) : ZMod (p ^ a) := if encode w ∈ S then encode w else -(encode w)
  have hpick_mem : ∀ w, pick w ∈ S := fun w => by
    dsimp only [pick]
    split_ifs with h
    · exact h
    · by_contra hnot
      exact h ((hskew (encode w) (henc_ne_zero w)).mpr hnot)
  have hpick_unit : ∀ w, IsUnit (pick w) := fun w => by
    dsimp only [pick]; split_ifs
    · exact henc_unit w
    · exact (henc_unit w).neg
  have hpick_inj : Function.Injective pick := by
    intro w1 w2 h
    have h2ne : (1 : ZMod p) ≠ (-1 : ZMod p) := by
      intro heq
      have h20 : ((2 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination heq
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h20
      have := Nat.le_of_dvd (by decide) hdvd; omega
    dsimp only [pick] at h
    split_ifs at h with h1 h2 h2'
    · exact henc_inj h
    · exfalso
      have hp1 := congrArg (ZMod.castHom hp_dvd_pa (ZMod p)) h
      rw [map_neg, henc_mod_p, henc_mod_p] at hp1
      exact h2ne hp1
    · exfalso
      have hp1 := congrArg (ZMod.castHom hp_dvd_pa (ZMod p)) h
      rw [map_neg, henc_mod_p, henc_mod_p] at hp1
      exact h2ne hp1.symm
    · exact henc_inj (neg_inj.mp h)
  -- Exact valuation of `pick w2 - pick w1` when `col w1 = col w2` and first diff is `d`
  have hpick_diff : ∀ (w1 w2 : Fin (m + 1) → Fin p) (d : Fin (m + 1)),
      col w1 = col w2 → (∀ j < d, w1 j = w2 j) → w1 d ≠ w2 d →
      ∃ s : ZMod (p ^ a), IsUnit s ∧ pick w2 = pick w1 + (p ^ (d.val + 1) : ZMod (p ^ a)) * s := by
    intro w1 w2 d hcol hpre hdif
    have hsame : encode w1 ∈ S ↔ encode w2 ∈ S := by
      simpa [col] using hcol
    -- Compute `encode w2 - encode w1 = p ^ (d.val + 1) * s0` for a unit `s0`
    let s0 : ZMod (p ^ a) :=
      ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => d ≤ i),
        (((w2 i).val : ZMod (p ^ a)) - ((w1 i).val : ZMod (p ^ a))) *
          (p ^ (i.val - d.val) : ZMod (p ^ a))
    have hdiff_enc : encode w2 - encode w1 = (p ^ (d.val + 1) : ZMod (p ^ a)) * s0 := by
      dsimp only [encode, encodeNat, s0]
      push_cast
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
      have hsub : ∀ i ∈ (Finset.univ : Finset (Fin (m + 1))),
          i ∉ Finset.univ.filter (fun i : Fin (m + 1) => d ≤ i) →
          ((w2 i).val : ZMod (p ^ a)) * (p : ZMod (p ^ a)) ^ (i.val + 1) -
          ((w1 i).val : ZMod (p ^ a)) * (p : ZMod (p ^ a)) ^ (i.val + 1) = 0 := by
        intro i _ hi
        have hlt : i < d := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi; exact hi
        rw [hpre i hlt, sub_self]
      rw [← Finset.sum_subset (Finset.filter_subset _ _) hsub]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hdi : d.val ≤ i.val := (Finset.mem_filter.mp hi).2
      have hexp : i.val + 1 = (d.val + 1) + (i.val - d.val) := by omega
      rw [hexp, pow_add]; ring
    have hs0_unit : IsUnit s0 := by
      rw [isUnit_zmod_pow_iff hp ha1]
      intro hdv
      have h0 : ZMod.castHom hp_dvd_pa (ZMod p) s0 = 0 := by
        rw [← ZMod.natCast_zmod_val s0, map_natCast, ZMod.natCast_eq_zero_iff]; exact hdv
      dsimp only [s0] at h0
      rw [map_sum] at h0
      have honly : ∀ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => d ≤ i), i ≠ d →
          ZMod.castHom hp_dvd_pa (ZMod p)
            ((((w2 i).val : ZMod (p ^ a)) - ((w1 i).val : ZMod (p ^ a))) *
              (p ^ (i.val - d.val) : ZMod (p ^ a))) = 0 := by
        intro i hi hne
        have hlt : d.val < i.val := lt_of_le_of_ne (Finset.mem_filter.mp hi).2 (fun he => hne (Fin.ext he.symm))
        rw [map_mul, map_pow, map_natCast, ZMod.natCast_self, zero_pow (by omega : i.val - d.val ≠ 0), mul_zero]
      rw [Finset.sum_eq_single d honly (fun hnot => False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩)))] at h0
      simp only [Nat.sub_self, pow_zero, mul_one, map_sub, map_natCast] at h0
      have hEq : ((w2 d).val : ZMod p) = ((w1 d).val : ZMod p) := sub_eq_zero.mp h0
      have hveq : (w2 d).val = (w1 d).val := by
        have := congrArg ZMod.val hEq
        rwa [ZMod.val_natCast_of_lt (w2 d).isLt, ZMod.val_natCast_of_lt (w1 d).isLt] at this
      exact hdif (Fin.ext hveq.symm)
    dsimp only [pick]
    by_cases h1 : encode w1 ∈ S
    · have h2 : encode w2 ∈ S := hsame.mp h1
      rw [if_pos h1, if_pos h2]
      refine ⟨s0, hs0_unit, ?_⟩
      linear_combination hdiff_enc
    · have h2 : encode w2 ∉ S := fun h => h1 (hsame.mpr h)
      rw [if_neg h1, if_neg h2]
      refine ⟨-s0, hs0_unit.neg, ?_⟩
      linear_combination -hdiff_enc
  -- Run the exact `p`-ary tree matching!
  let colT : (Fin (m + 1) → Fin (2 * t + 1)) → Bool := fun w => col (fun i => ⟨(w i).val, by rw [hp_eq]; exact (w i).isLt⟩)
  obtain ⟨eTree, heCol, hePre, heDif⟩ := tree_match t ht1 m colT
  let castW (w : Fin (m + 1) → Fin (2 * t + 1)) : Fin (m + 1) → Fin p :=
    fun i => ⟨(w i).val, by rw [hp_eq]; exact (w i).isLt⟩
  have hcastW_inj : Function.Injective castW := fun w1 w2 h => by
    funext i
    have hi := congrArg Fin.val (congrFun h i)
    exact Fin.ext hi
  -- Enumerate non-units in `S` at each valuation level `d : Fin (m + 1)` (`b = d.val + 1`)
  let levelSet (d : Fin (m + 1)) : Finset (ZMod (p ^ a)) :=
    S.filter (fun x => Nat.gcd x.val (p ^ a) = p ^ (d.val + 1))
  have hlevel_card : ∀ d : Fin (m + 1), (levelSet d).card = t * (2 * t + 1) ^ (m - d.val) := by
    intro d
    have h := card_nonunits_level hp hp_eq (by omega : 1 ≤ d.val + 1) (by omega : d.val + 1 < a) hzero hskew
    rw [← hp_eq]
    have hsub : a - (d.val + 1) - 1 = m - d.val := by omega
    rwa [hsub] at h
  let enumL (d : Fin (m + 1)) : Fin (t * (2 * t + 1) ^ (m - d.val)) ≃ levelSet d :=
    Fintype.equivOfCardEq (by simp [hlevel_card d])
  -- Index type of all elements in `R`: each `(d, i)` gives 3 elements `(non-unit, u, v)`
  let Idx := Σ d : Fin (m + 1), Fin (t * (2 * t + 1) ^ (m - d.val))
  let elemOf : Idx × Fin 3 → ZMod (p ^ a) := fun ⟨⟨d, i⟩, role⟩ =>
    match role with
    | 0 => (enumL d i).val
    | 1 => pick (castW (eTree (some ⟨d, i, 0⟩)))
    | 2 => pick (castW (eTree (some ⟨d, i, 1⟩)))
  have helem_nonunit : ∀ (d : Fin (m + 1)) i, ¬ IsUnit (enumL d i).val := by
    intro d i hu
    have hg : Nat.gcd (enumL d i).val.val (p ^ a) = p ^ (d.val + 1) :=
      (Finset.mem_filter.mp (enumL d i).property).2
    have h1 : Nat.gcd (enumL d i).val.val (p ^ a) = 1 :=
      (ZMod.isUnit_iff_coprime _ _).mp (by simpa using hu)
    rw [h1] at hg
    have hlt : 1 < p ^ (d.val + 1) := one_lt_pow₀ hp.one_lt (by omega)
    omega
  have helem_inj : Function.Injective elemOf := by
    rintro ⟨⟨d1, i1⟩, r1⟩ ⟨⟨d2, i2⟩, r2⟩ h
    fin_cases r1 <;> fin_cases r2
    · dsimp only [elemOf] at h
      have hg1 : Nat.gcd (enumL d1 i1).val.val (p ^ a) = p ^ (d1.val + 1) :=
        (Finset.mem_filter.mp (enumL d1 i1).property).2
      have hg2 : Nat.gcd (enumL d2 i2).val.val (p ^ a) = p ^ (d2.val + 1) :=
        (Finset.mem_filter.mp (enumL d2 i2).property).2
      rw [h] at hg1
      have hpeq : p ^ (d1.val + 1) = p ^ (d2.val + 1) := hg1.symm.trans hg2
      have hd_eq : d1 = d2 := Fin.ext (by
        have := Nat.pow_right_injective hp.two_le hpeq; omega)
      subst hd_eq
      have hi_eq : i1 = i2 := (enumL d1).injective (Subtype.ext h)
      rw [hi_eq]
    · dsimp only [elemOf] at h; exact False.elim (helem_nonunit d1 i1 (h ▸ hpick_unit _))
    · dsimp only [elemOf] at h; exact False.elim (helem_nonunit d1 i1 (h ▸ hpick_unit _))
    · dsimp only [elemOf] at h; exact False.elim (helem_nonunit d2 i2 (h.symm ▸ hpick_unit _))
    · dsimp only [elemOf] at h
      have h1 := eTree.injective (hcastW_inj (hpick_inj h))
      injection h1 with h1'
      have hdeq : d1 = d2 := congrArg Sigma.fst h1'
      subst hdeq
      have hieq : i1 = i2 := congrArg Prod.fst (eq_of_heq (Sigma.ext_iff.mp h1').2)
      rw [hieq]
    · dsimp only [elemOf] at h
      have h1 := eTree.injective (hcastW_inj (hpick_inj h))
      injection h1 with h1'
      have hdeq : d1 = d2 := congrArg Sigma.fst h1'
      subst hdeq
      have h01 : (0 : Fin 2) = 1 := congrArg Prod.snd (eq_of_heq (Sigma.ext_iff.mp h1').2)
      simp at h01
    · dsimp only [elemOf] at h; exact False.elim (helem_nonunit d2 i2 (h.symm ▸ hpick_unit _))
    · dsimp only [elemOf] at h
      have h1 := eTree.injective (hcastW_inj (hpick_inj h))
      injection h1 with h1'
      have hdeq : d1 = d2 := congrArg Sigma.fst h1'
      subst hdeq
      have h10 : (1 : Fin 2) = 0 := congrArg Prod.snd (eq_of_heq (Sigma.ext_iff.mp h1').2)
      simp at h10
    · dsimp only [elemOf] at h
      have h1 := eTree.injective (hcastW_inj (hpick_inj h))
      injection h1 with h1'
      have hdeq : d1 = d2 := congrArg Sigma.fst h1'
      subst hdeq
      have hieq : i1 = i2 := congrArg Prod.fst (eq_of_heq (Sigma.ext_iff.mp h1').2)
      rw [hieq]
  -- Define `R` and the 3-cycle decomposition per triple `(d, i)`
  let R : Finset (ZMod (p ^ a)) := Finset.univ.image elemOf
  have hR_sub : R ⊆ S := by
    intro x hx
    obtain ⟨⟨⟨d, i⟩, role⟩, _, rfl⟩ := Finset.mem_image.mp hx
    fin_cases role
    · exact (Finset.mem_filter.mp (enumL d i).property).1
    · exact hpick_mem _
    · exact hpick_mem _
  have hR_units : ∀ x ∈ S, x ∉ R → IsUnit x := by
    intro x hxS hxR
    by_contra hnu
    have hxne : x ≠ 0 := fun h0 => hzero (h0 ▸ hxS)
    have hpdvd : p ∣ x.val := by
      have := (isUnit_zmod_pow_iff hp ha1 x).not.mp hnu
      rwa [not_not] at this
    have hg_dvd : Nat.gcd x.val (p ^ a) ∣ p ^ a := Nat.gcd_dvd_right _ _
    obtain ⟨b, hba_le, hgb⟩ := (Nat.dvd_prime_pow hp).mp hg_dvd
    have hb1 : 1 ≤ b := by
      by_contra h0
      have hb0 : b = 0 := by omega
      rw [hb0, pow_zero] at hgb
      have hp1 : p ∣ 1 := by have h1 := Nat.dvd_gcd hpdvd hp_dvd_pa; rwa [hgb] at h1
      exact hp.not_dvd_one hp1
    have hba_lt : b < a := by
      by_contra hge
      have hba_eq : b = a := by omega
      rw [hba_eq] at hgb
      have hpa_dvd : p ^ a ∣ x.val := by have h1 := Nat.gcd_dvd_left x.val (p ^ a); rwa [hgb] at h1
      have hx0 : x = 0 := by
        rw [← ZMod.natCast_zmod_val x, ZMod.natCast_eq_zero_iff]; exact hpa_dvd
      exact hxne hx0
    let d : Fin (m + 1) := ⟨b - 1, by omega⟩
    have hx_mem : x ∈ levelSet d := Finset.mem_filter.mpr ⟨hxS, by
      dsimp [d]; rw [Nat.sub_add_cancel hb1]; exact hgb⟩
    let i := (enumL d).symm ⟨x, hx_mem⟩
    apply hxR
    refine Finset.mem_image.mpr ⟨(⟨d, i⟩, 0), Finset.mem_univ _, ?_⟩
    simp [elemOf, i]
  -- Apply `triple_decomp` to every `idx : Idx`
  have htriple : ∀ idx : Idx,
      ∃ f : Fin 3 → Perm (ZMod (p ^ a)),
        (∀ role x, f role x - x ∈ ({elemOf (idx, 0), elemOf (idx, 1), elemOf (idx, 2)} : Finset (ZMod (p ^ a)))) ∧
        (∀ r1 r2 x, r1 ≠ r2 → f r1 x ≠ f r2 x) ∧
        (∀ role z, ∃ r : ℕ, (f role ^ r) 0 = z) := by
    rintro ⟨d, i⟩
    have hg : Nat.gcd (enumL d i).val.val (p ^ a) = p ^ (d.val + 1) :=
      (Finset.mem_filter.mp (enumL d i).property).2
    obtain ⟨c, hc_u, hd_eq⟩ := eq_pow_mul_unit_of_gcd hp (by omega : d.val + 1 < a) hg
    let w1 := castW (eTree (some ⟨d, i, 0⟩))
    let w2 := castW (eTree (some ⟨d, i, 1⟩))
    have hcol_eq : col w1 = col w2 := heCol d i
    have hpre_eq : ∀ j < d, w1 j = w2 j := fun j hj => by
      dsimp only [w1, w2, castW]; exact Fin.ext (congrArg (@Fin.val (2 * t + 1)) (hePre d i j hj))
    have hdif_ne : w1 d ≠ w2 d := fun he =>
      heDif d i (Fin.ext (congrArg (@Fin.val p) he))
    obtain ⟨s, hs_u, hv_eq⟩ := hpick_diff w1 w2 d hcol_eq hpre_eq hdif_ne
    obtain ⟨f1, f2, f3, hm1, hm2, hm3, hdis, ht1, ht2, ht3⟩ :=
      triple_decomp hp ⟨t, hp_eq⟩ (by omega : 1 ≤ d.val + 1) (by omega : d.val + 1 < a)
        (hpick_unit w1) hc_u hs_u
    have hset : ({((p ^ (d.val + 1) : ℕ) : ZMod (p ^ a)) * c, pick w1,
        pick w1 + ((p ^ (d.val + 1) : ℕ) : ZMod (p ^ a)) * s} : Finset (ZMod (p ^ a))) =
        {elemOf (⟨d, i⟩, 0), elemOf (⟨d, i⟩, 1), elemOf (⟨d, i⟩, 2)} := by
      dsimp only [elemOf]
      push_cast
      rw [← hd_eq, ← hv_eq]
    rw [hset] at hm1 hm2 hm3
    refine ⟨![f1, f2, f3], ?_, ?_, ?_⟩
    · intro role x; fin_cases role
      · exact hm1 x
      · exact hm2 x
      · exact hm3 x
    · intro r1 r2 x hne
      fin_cases r1 <;> fin_cases r2
      · exact False.elim (hne rfl)
      · exact (hdis x).1
      · exact (hdis x).2.1
      · exact (hdis x).1.symm
      · exact False.elim (hne rfl)
      · exact (hdis x).2.2
      · exact (hdis x).2.1.symm
      · exact (hdis x).2.2.symm
      · exact False.elim (hne rfl)
    · intro role z; fin_cases role
      · exact ht1 z
      · exact ht2 z
      · exact ht3 z
  let tripF : Idx → Fin 3 → Perm (ZMod (p ^ a)) := fun idx => Classical.choose (htriple idx)
  have htrip_mem : ∀ idx role x,
      tripF idx role x - x ∈ ({elemOf (idx, 0), elemOf (idx, 1), elemOf (idx, 2)} : Finset (ZMod (p ^ a))) :=
    fun idx => (Classical.choose_spec (htriple idx)).1
  have htrip_dis : ∀ idx r1 r2 x, r1 ≠ r2 → tripF idx r1 x ≠ tripF idx r2 x :=
    fun idx => (Classical.choose_spec (htriple idx)).2.1
  have htrip_trans : ∀ idx role z, ∃ r : ℕ, (tripF idx role ^ r) 0 = z :=
    fun idx => (Classical.choose_spec (htriple idx)).2.2
  -- Equivalence `Idx × Fin 3 ≃ R`
  let toR : Idx × Fin 3 → R := fun p => ⟨elemOf p, Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩⟩
  have htoR_bij : Function.Bijective toR := by
    refine ⟨fun a b hab => helem_inj (congrArg Subtype.val hab), ?_⟩
    rintro ⟨x, hx⟩
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨p, rfl⟩
  let eR : Idx × Fin 3 ≃ R := Equiv.ofBijective toR htoR_bij
  have hmem_R : ∀ (idx : Idx) (role : Fin 3), elemOf (idx, role) ∈ R := fun idx role =>
    Finset.mem_image_of_mem elemOf (Finset.mem_univ (idx, role))
  have hidx_of_mem : ∀ (idx1 idx2 : Idx) (z : ZMod (p ^ a)),
      z ∈ ({elemOf (idx1, 0), elemOf (idx1, 1), elemOf (idx1, 2)} : Finset (ZMod (p ^ a))) →
      z ∈ ({elemOf (idx2, 0), elemOf (idx2, 1), elemOf (idx2, 2)} : Finset (ZMod (p ^ a))) →
      idx1 = idx2 := by
    intro idx1 idx2 z hz1 hz2
    have hex1 : ∃ r1 : Fin 3, z = elemOf (idx1, r1) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz1
      rcases hz1 with h | h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
    have hex2 : ∃ r2 : Fin 3, z = elemOf (idx2, r2) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz2
      rcases hz2 with h | h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
    obtain ⟨r1, hr1⟩ := hex1
    obtain ⟨r2, hr2⟩ := hex2
    exact congrArg Prod.fst (@helem_inj (idx1, r1) (idx2, r2) (hr1.symm.trans hr2))
  refine ⟨R, hR_sub, hR_units, fun y => tripF (eR.symm y).1 (eR.symm y).2, ?_, ?_, ?_⟩
  · intro y x
    dsimp only
    have hmem := htrip_mem (eR.symm y).1 (eR.symm y).2 x
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h
    · rw [h]; exact hmem_R (eR.symm y).1 0
    · rw [h]; exact hmem_R (eR.symm y).1 1
    · rw [h]; exact hmem_R (eR.symm y).1 2
  · intro y1 y2 x hne heq
    dsimp only at heq
    have hp_ne : eR.symm y1 ≠ eR.symm y2 := eR.symm.injective.ne hne
    by_cases hidx : (eR.symm y1).1 = (eR.symm y2).1
    · have hrole : (eR.symm y1).2 ≠ (eR.symm y2).2 := fun hr =>
        hp_ne (Prod.ext hidx hr)
      rw [hidx] at heq
      exact htrip_dis (eR.symm y2).1 (eR.symm y1).2 (eR.symm y2).2 x hrole heq
    · have hm1 := htrip_mem (eR.symm y1).1 (eR.symm y1).2 x
      have hm2 := htrip_mem (eR.symm y2).1 (eR.symm y2).2 x
      rw [heq] at hm1
      exact hidx (hidx_of_mem _ _ _ hm1 hm2)
  · intro y z
    exact htrip_trans (eR.symm y).1 (eR.symm y).2 z

end OMA.MO97194H1

theorem OMA.solution : OMA.R_mo_97194_R1_H1_R1.H1 :=
  OMA.MO97194H1.solution_aux
