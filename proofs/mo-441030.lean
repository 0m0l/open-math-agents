import OMAStatements.S_mo_441030

open OMA.S_mo_441030

namespace OMA_mo_441030_Proof

/-! ### Part 1: Failure of the Pushout Decomposition (`n = 1, Y = Δ^0`) -/

private theorem part1 :
    ∃ τ : (ssetProd (stdSimplex 1) (rightCone ptSSet)).simplex 2,
      ¬ (joinInProdSub 1 ptSSet).mem τ ∧ ¬ (cylBoundarySub 1 ptSSet).mem τ := by
  let σ1 : MonoMap 2 1 := {
    toFun := fun t => if t.val = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩
    monotone := fun {i j} h => by
      by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0 <;> simp [hi, hj] <;> omega
  }
  let σ2 : (rightCone ptSSet).simplex 2 :=
    .mid 1 0 rfl
      { toFun := fun _ => ⟨0, by omega⟩, monotone := fun _ => Nat.le_refl 0 }
      { toFun := fun _ => ⟨0, by omega⟩, monotone := fun _ => Nat.le_refl 0 }
  refine ⟨(σ1, σ2), ?_, ?_⟩
  · intro hA
    have h1 := hA ⟨1, by omega⟩
    have hv : ∃ y : ptSSet.simplex 0,
        (rightCone ptSSet).map ({ toFun := fun _ => ⟨1, by omega⟩, monotone := fun _ => Nat.le_refl _ } : MonoMap 0 2) σ2 = .inl y := by
      refine ⟨{ toFun := fun _ => ⟨0, by omega⟩, monotone := fun _ => Nat.le_refl 0 }, ?_⟩
      rfl
    have h0 := h1 hv
    simp [σ1] at h0
  · intro hB
    rcases hB with ⟨y, hy⟩ | ⟨j, hj⟩
    · cases hy
    · have hj2 : j.val = 0 ∨ j.val = 1 := by omega
      rcases hj2 with h0 | h1
      · exact hj ⟨0, by omega⟩ (Fin.ext (by dsimp [σ1]; omega))
      · exact hj ⟨1, by omega⟩ (Fin.ext (by dsimp [σ1]; omega))

/-! ### Part 2: Disproof via `K(ℤ/2, 2) → Δ^0` -/

private structure K2Simplex (k : Nat) where
  val : Fin (k + 1) → Fin (k + 1) → Fin (k + 1) → Bool
  deg : ∀ a b c : Fin (k + 1), ¬ (a.val < b.val ∧ b.val < c.val) → val a b c = false
  cocycle : ∀ a b c d : Fin (k + 1), a.val ≤ b.val → b.val ≤ c.val → c.val ≤ d.val →
    xor (xor (val b c d) (val a c d)) (xor (val a b d) (val a b c)) = false

private theorem k2Simplex_ext {k : Nat} {x y : K2Simplex k}
    (h : ∀ a b c, x.val a b c = y.val a b c) : x = y := by
  cases x; cases y; congr 1; funext a b c; exact h a b c

private def k2SSet : SSet where
  simplex := K2Simplex
  map := fun f σ => {
    val := fun a b c => σ.val (f.toFun a) (f.toFun b) (f.toFun c)
    deg := fun _ _ _ h => σ.deg _ _ _ (fun ⟨h1, h2⟩ => h ⟨
      Nat.lt_of_not_ge (fun hge => Nat.not_lt_of_ge (f.monotone hge) h1),
      Nat.lt_of_not_ge (fun hge => Nat.not_lt_of_ge (f.monotone hge) h2)⟩)
    cocycle := fun _ _ _ _ hab hbc hcd =>
      σ.cocycle _ _ _ _ (f.monotone hab) (f.monotone hbc) (f.monotone hcd)
  }
  map_id := fun _ => rfl
  map_comp := fun _ _ _ => rfl

private def k2Zero (k : Nat) : K2Simplex k where
  val := fun _ _ _ => false
  deg := fun _ _ _ _ => rfl
  cocycle := fun _ _ _ _ _ _ _ => rfl

private def toPt (X : SSet) : SSetHom X ptSSet where
  onSimplex := fun _ _ => { toFun := fun _ => ⟨0, by omega⟩, monotone := fun _ => Nat.le_refl 0 }
  natural := fun _ _ => rfl

private theorem ptSSet_eq {k : Nat} (x y : ptSSet.simplex k) : x = y := by
  cases x with | mk f1 _ =>
  cases y with | mk f2 _ =>
  congr 1; funext t; exact Fin.ext (by dsimp; omega)

private theorem monoMap_ext {m n : Nat} {f g : MonoMap m n}
    (h : ∀ t : Fin (m + 1), (f.toFun t).val = (g.toFun t).val) : f = g := by
  cases f; cases g; congr 1; funext t; exact Fin.ext (h t)

private theorem rightCone_mid_eq {a b c d : ptSSet.simplex 0} :
    JoinSimplex.mid 0 0 rfl a b = JoinSimplex.mid 0 0 rfl c d := by
  rw [ptSSet_eq a c, ptSSet_eq b d]

private theorem ssetHom_ext {A B : SSet} {f g : SSetHom A B}
    (h : ∀ n x, f.onSimplex n x = g.onSimplex n x) : f = g := by
  cases f; cases g; congr 1; funext n x; exact h n x

set_option maxHeartbeats 800000 in
private theorem k2_isInnerFibration : IsInnerFibration (toPt k2SSet) := by
  intro n i hi0 hin u v _
  -- Define `mkTri` taking `hab : a.val ≤ b.val` and `hbc : b.val ≤ c.val`
  let mkTri (a b c : Fin (n + 1)) (hab : a.val ≤ b.val) (hbc : b.val ≤ c.val) : MonoMap 2 n := {
    toFun := fun t => if t.val = 0 then a else if t.val = 1 then b else c
    monotone := fun {t₁ t₂} h => by
      by_cases h10 : t₁.val = 0 <;> by_cases h11 : t₁.val = 1 <;>
      by_cases h20 : t₂.val = 0 <;> by_cases h21 : t₂.val = 1 <;>
      simp [h10, h11, h20, h21] <;> omega
  }
  have hmkTri_0 : ∀ a b c hab hbc, (mkTri a b c hab hbc).toFun ⟨0, by omega⟩ = a := fun _ _ _ _ _ => rfl
  have hmkTri_1 : ∀ a b c hab hbc, (mkTri a b c hab hbc).toFun ⟨1, by omega⟩ = b := fun _ _ _ _ _ => rfl
  have hmkTri_2 : ∀ a b c hab hbc, (mkTri a b c hab hbc).toFun ⟨2, by omega⟩ = c := fun _ _ _ _ _ => rfl
  -- Note `n ≥ 2` since `0 < i < n`
  have hn2 : 2 ≤ n := by omega
  -- Construct `σ : K2Simplex n`
  -- Case 1: `n = 2` -> `σ = k2Zero 2`
  -- Case 2: `n = 3` -> for `a < b < c`, if `{a,b,c}` misses some `j ≠ i`, read from `u`; else (it misses `i`), take xor of the other 3 triples!
  -- Case 3: `n ≥ 4` -> every `a < b < c` misses some `j ≠ i`, read from `u`!
  -- Unified formula for `val a b c`:
  let readU (a b c : Fin (n + 1)) (hab : a.val ≤ b.val) (hbc : b.val ≤ c.val)
      (hm : (hornSub n i).mem (mkTri a b c hab hbc)) : Bool :=
    (u.onSimplex 2 ⟨mkTri a b c hab hbc, hm⟩).val ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
  have hreadU_eq : ∀ (k : Nat) (φ : MonoMap k n) (hφ : (hornSub n i).mem φ)
      (a b c : Fin (k + 1)) (hab : a.val ≤ b.val) (hbc : b.val ≤ c.val)
      (hm : (hornSub n i).mem (mkTri (φ.toFun a) (φ.toFun b) (φ.toFun c) (φ.monotone hab) (φ.monotone hbc))),
      (u.onSimplex k ⟨φ, hφ⟩).val a b c =
      readU (φ.toFun a) (φ.toFun b) (φ.toFun c) (φ.monotone hab) (φ.monotone hbc) hm := by
    intro k φ hφ a b c hab hbc hm
    let ψ : MonoMap 2 k := {
      toFun := fun t => if t.val = 0 then a else if t.val = 1 then b else c
      monotone := fun {t₁ t₂} h => by
        by_cases h10 : t₁.val = 0 <;> by_cases h11 : t₁.val = 1 <;>
        by_cases h20 : t₂.val = 0 <;> by_cases h21 : t₂.val = 1 <;>
        simp [h10, h11, h20, h21] <;> omega
    }
    have hcomp : monoComp φ ψ = mkTri (φ.toFun a) (φ.toFun b) (φ.toFun c) (φ.monotone hab) (φ.monotone hbc) := by
      cases φ; dsimp [monoComp, mkTri, ψ]; congr 1; funext t
      by_cases h0 : t.val = 0 <;> by_cases h1 : t.val = 1 <;> simp [h0, h1]
    have hnat := u.natural ψ ⟨φ, hφ⟩
    have hsub : (hornSub n i).toSSet.map ψ ⟨φ, hφ⟩ = ⟨mkTri (φ.toFun a) (φ.toFun b) (φ.toFun c) (φ.monotone hab) (φ.monotone hbc), hm⟩ :=
      Subtype.ext hcomp
    rw [hsub] at hnat
    have hv := congrArg (fun x : K2Simplex 2 => x.val ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩) hnat
    exact hv.symm
  -- For `n = 2`, `k2Zero 2` works immediately!
  by_cases hn_eq2 : n = 2
  · subst hn_eq2
    refine ⟨{ onSimplex := fun _ φ => k2SSet.map φ (k2Zero 2), natural := fun _ _ => rfl }, ?_, ?_⟩
    · apply ssetHom_ext; intro k ⟨φ, ⟨j, hji, hj⟩⟩
      apply k2Simplex_ext; intro a b c
      by_cases hlt : a.val < b.val ∧ b.val < c.val
      · -- `φ a < φ b < φ c`? If not, `u` gives `false`! If yes, `φ` would be surjective onto `Fin 3`, contradicting `hj`!
        by_cases hflt : (φ.toFun a).val < (φ.toFun b).val ∧ (φ.toFun b).val < (φ.toFun c).val
        · exfalso
          have : (φ.toFun a).val = 0 ∧ (φ.toFun b).val = 1 ∧ (φ.toFun c).val = 2 := by omega
          have hj3 : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
          rcases hj3 with h0 | h1 | h2
          · exact hj a (Fin.ext (by dsimp; omega))
          · exact hj b (Fin.ext (by dsimp; omega))
          · exact hj c (Fin.ext (by dsimp; omega))
        · -- `u.onSimplex k ⟨φ, _⟩` is `false` at `(a, b, c)` because `φ` collapses two of `{a, b, c}`!
          have h0 := hreadU_eq k φ ⟨j, hji, hj⟩ a b c (Nat.le_of_lt hlt.1) (Nat.le_of_lt hlt.2)
            ⟨j, hji, fun t => by dsimp [mkTri]; split; exact hj a; split; exact hj b; exact hj c⟩
          -- Actually `u` on `mkTri (φ a) (φ b) (φ c)` has `φ a = φ b` or `φ b = φ c`, so it factors through `MonoMap 1 2`!
          -- Even simpler: if `φ a = φ b`, pull back along `d : MonoMap 2 2` sending `0,1 ↦ a, 2 ↦ c`?
          -- Wait: `u.onSimplex 2` on `mkTri (φ a) (φ b) (φ c)` satisfies `u.natural` for `s : MonoMap 2 1`!
          -- In `K2Simplex 1`, `val` is ALWAYS `false` (no `0 < 1 < 2` in `Fin 2`)!
          have hcol : (φ.toFun a) = (φ.toFun b) ∨ (φ.toFun b) = (φ.toFun c) := by
            have h1 := φ.monotone (Nat.le_of_lt hlt.1)
            have h2 := φ.monotone (Nat.le_of_lt hlt.2)
            rcases Nat.eq_or_lt_of_le h1 with e1 | l1
            · left; exact Fin.ext e1
            · rcases Nat.eq_or_lt_of_le h2 with e2 | l2
              · right; exact Fin.ext e2
              · exact False.elim (hflt ⟨l1, l2⟩)
          have hfalse : readU (φ.toFun a) (φ.toFun b) (φ.toFun c) (φ.monotone (Nat.le_of_lt hlt.1))
              (φ.monotone (Nat.le_of_lt hlt.2))
              ⟨j, hji, fun t => by dsimp [mkTri]; split; exact hj a; split; exact hj b; exact hj c⟩ = false := by
            rcases hcol with hab | hbc
            · let φ1 : MonoMap 1 2 := {
                toFun := fun t => if t.val = 0 then φ.toFun a else φ.toFun c
                monotone := fun {t₁ t₂} h => by
                  by_cases h1 : t₁.val = 0 <;> by_cases h2 : t₂.val = 0 <;> simp [h1, h2]
                  · exact φ.monotone (Nat.le_of_lt (Nat.lt_trans hlt.1 hlt.2))
                  · omega
              }
              let s : MonoMap 2 1 := {
                toFun := fun t => if t.val ≤ 1 then ⟨0, by omega⟩ else ⟨1, by omega⟩
                monotone := fun {t₁ t₂} h => by
                  by_cases h1 : t₁.val ≤ 1 <;> by_cases h2 : t₂.val ≤ 1 <;> simp [h1, h2] <;> omega
              }
              have hcomp : monoComp φ1 s = mkTri (φ.toFun a) (φ.toFun b) (φ.toFun c)
                  (φ.monotone (Nat.le_of_lt hlt.1)) (φ.monotone (Nat.le_of_lt hlt.2)) := by
                dsimp [monoComp, φ1, s, mkTri]; congr 1; funext t
                by_cases h0 : t.val = 0 <;> by_cases h1 : t.val = 1 <;> simp [h0, h1, hab]
                have : ¬ t.val ≤ 1 := by omega
                simp [this]
              have hφ1m : (hornSub 2 i).mem φ1 := ⟨j, hji, fun t => by dsimp [φ1]; split; exact hj a; exact hj c⟩
              have hnat := u.natural s ⟨φ1, hφ1m⟩
              have hsub : (hornSub 2 i).toSSet.map s ⟨φ1, hφ1m⟩ =
                  ⟨mkTri (φ.toFun a) (φ.toFun b) (φ.toFun c) (φ.monotone (Nat.le_of_lt hlt.1)) (φ.monotone (Nat.le_of_lt hlt.2)),
                   ⟨j, hji, fun t => by dsimp [mkTri]; split; exact hj a; split; exact hj b; exact hj c⟩⟩ := Subtype.ext hcomp
              rw [hsub] at hnat
              have hv := congrArg (fun x : K2Simplex 2 => x.val ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩) hnat
              exact hv.trans ((u.onSimplex 1 ⟨φ1, hφ1m⟩).deg _ _ _ (by dsimp [s]; omega))
            · let φ1 : MonoMap 1 2 := {
                toFun := fun t => if t.val = 0 then φ.toFun a else φ.toFun b
                monotone := fun {t₁ t₂} h => by
                  by_cases h1 : t₁.val = 0 <;> by_cases h2 : t₂.val = 0 <;> simp [h1, h2]
                  · exact φ.monotone (Nat.le_of_lt hlt.1)
                  · omega
              }
              let s : MonoMap 2 1 := {
                toFun := fun t => if t.val = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩
                monotone := fun {t₁ t₂} h => by
                  by_cases h1 : t₁.val = 0 <;> by_cases h2 : t₂.val = 0 <;> simp [h1, h2] <;> omega
              }
              have hcomp : monoComp φ1 s = mkTri (φ.toFun a) (φ.toFun b) (φ.toFun c)
                  (φ.monotone (Nat.le_of_lt hlt.1)) (φ.monotone (Nat.le_of_lt hlt.2)) := by
                dsimp [monoComp, φ1, s, mkTri]; congr 1; funext t
                by_cases h0 : t.val = 0 <;> by_cases h1 : t.val = 1 <;> simp [h0, h1, hbc]
              have hφ1m : (hornSub 2 i).mem φ1 := ⟨j, hji, fun t => by dsimp [φ1]; split; exact hj a; exact hj b⟩
              have hnat := u.natural s ⟨φ1, hφ1m⟩
              have hsub : (hornSub 2 i).toSSet.map s ⟨φ1, hφ1m⟩ =
                  ⟨mkTri (φ.toFun a) (φ.toFun b) (φ.toFun c) (φ.monotone (Nat.le_of_lt hlt.1)) (φ.monotone (Nat.le_of_lt hlt.2)),
                   ⟨j, hji, fun t => by dsimp [mkTri]; split; exact hj a; split; exact hj b; exact hj c⟩⟩ := Subtype.ext hcomp
              rw [hsub] at hnat
              have hv := congrArg (fun x : K2Simplex 2 => x.val ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩) hnat
              exact hv.trans ((u.onSimplex 1 ⟨φ1, hφ1m⟩).deg _ _ _ (by dsimp [s]; omega))
          rw [h0, hfalse]; rfl
      · exact ((u.onSimplex k ⟨φ, ⟨j, hji, hj⟩⟩).deg a b c hlt).symm
    · apply ssetHom_ext; intro _ _; exact ptSSet_eq _ _
  · -- `n ≥ 3`:
    have hn3 : 3 ≤ n := by omega
    -- Define `val : Fin (n+1) → Fin (n+1) → Fin (n+1) → Bool`
    let val : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → Bool := fun a b c =>
      if hlt : a.val < b.val ∧ b.val < c.val then
        @dite _ ((hornSub n i).mem (mkTri a b c (Nat.le_of_lt hlt.1) (Nat.le_of_lt hlt.2)))
          (Classical.propDecidable _)
          (fun hm => readU a b c (Nat.le_of_lt hlt.1) (Nat.le_of_lt hlt.2) hm)
          (fun _ => if hn3' : n = 3 then
          if hi1 : i.val = 1 then
            xor (xor
              (readU ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ (show 1 ≤ 2 by omega) (show 2 ≤ 3 by omega)
                ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega,
                 fun t => by dsimp [mkTri]; split <;> (try split) <;> (intro h; have := congrArg Fin.val h; dsimp at this; omega)⟩)
              (readU ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨3, by omega⟩ (show 0 ≤ 1 by omega) (show 1 ≤ 3 by omega)
                ⟨⟨2, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega,
                 fun t => by dsimp [mkTri]; split <;> (try split) <;> (intro h; have := congrArg Fin.val h; dsimp at this; omega)⟩))
              (readU ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (show 0 ≤ 1 by omega) (show 1 ≤ 2 by omega)
                ⟨⟨3, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega,
                 fun t => by dsimp [mkTri]; split <;> (try split) <;> (intro h; have := congrArg Fin.val h; dsimp at this; omega)⟩)
          else
            xor (xor
              (readU ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ (show 1 ≤ 2 by omega) (show 2 ≤ 3 by omega)
                ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega,
                 fun t => by dsimp [mkTri]; split <;> (try split) <;> (intro h; have := congrArg Fin.val h; dsimp at this; omega)⟩)
              (readU ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ (show 0 ≤ 2 by omega) (show 2 ≤ 3 by omega)
                ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega,
                 fun t => by dsimp [mkTri]; split <;> (try split) <;> (intro h; have := congrArg Fin.val h; dsimp at this; omega)⟩))
              (readU ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (show 0 ≤ 1 by omega) (show 1 ≤ 2 by omega)
                ⟨⟨3, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega,
                 fun t => by dsimp [mkTri]; split <;> (try split) <;> (intro h; have := congrArg Fin.val h; dsimp at this; omega)⟩)
        else false)
      else false
    have hval_cocycle : ∀ a b c d : Fin (n + 1), a.val ≤ b.val → b.val ≤ c.val → c.val ≤ d.val →
        xor (xor (val b c d) (val a c d)) (xor (val a b d) (val a b c)) = false := by
      intro a b c d hab hbc hcd
      by_cases hstrict : a.val < b.val ∧ b.val < c.val ∧ c.val < d.val
      · -- 4 strictly increasing vertices `a < b < c < d` in `Fin (n+1)`.
        -- Case A: `{a, b, c, d}` misses some `j ≠ i` -> lies in `hornSub n i`, so `u.onSimplex 3` gives cocycle!
        by_cases h4in : ∃ j : Fin (n + 1), j ≠ i ∧ j ≠ a ∧ j ≠ b ∧ j ≠ c ∧ j ≠ d
        · obtain ⟨j, hji, hja, hjb, hjc, hjd⟩ := h4in
          let φ3 : MonoMap 3 n := {
            toFun := fun t => if t.val = 0 then a else if t.val = 1 then b else if t.val = 2 then c else d
            monotone := fun {t₁ t₂} h => by
              by_cases h10 : t₁.val = 0 <;> by_cases h11 : t₁.val = 1 <;> by_cases h12 : t₁.val = 2 <;>
              by_cases h20 : t₂.val = 0 <;> by_cases h21 : t₂.val = 1 <;> by_cases h22 : t₂.val = 2 <;>
              simp [h10, h11, h12, h20, h21, h22] <;> omega
          }
          have hφ3m : (hornSub n i).mem φ3 := ⟨j, hji, fun t => by
            dsimp [φ3]; split; exact hja.symm; split; exact hjb.symm; split; exact hjc.symm; exact hjd.symm⟩
          have hcc := (u.onSimplex 3 ⟨φ3, hφ3m⟩).cocycle ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩
            (show 0 ≤ 1 by omega) (show 1 ≤ 2 by omega) (show 2 ≤ 3 by omega)
          have h_bcd : val b c d = (u.onSimplex 3 ⟨φ3, hφ3m⟩).val ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ := by
            have hm : (hornSub n i).mem (mkTri b c d (Nat.le_of_lt hstrict.2.1) (Nat.le_of_lt hstrict.2.2)) :=
              ⟨j, hji, fun t => by dsimp [mkTri]; split; exact hjb.symm; split; exact hjc.symm; exact hjd.symm⟩
            dsimp only [val]; rw [dif_pos ⟨hstrict.2.1, hstrict.2.2⟩, dif_pos hm]
            exact (hreadU_eq 3 φ3 hφ3m ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ (show 1 ≤ 2 by omega) (show 2 ≤ 3 by omega) hm).symm
          have h_acd : val a c d = (u.onSimplex 3 ⟨φ3, hφ3m⟩).val ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ := by
            have hm : (hornSub n i).mem (mkTri a c d (Nat.le_of_lt (Nat.lt_trans hstrict.1 hstrict.2.1)) (Nat.le_of_lt hstrict.2.2)) :=
              ⟨j, hji, fun t => by dsimp [mkTri]; split; exact hja.symm; split; exact hjc.symm; exact hjd.symm⟩
            dsimp only [val]; rw [dif_pos ⟨Nat.lt_trans hstrict.1 hstrict.2.1, hstrict.2.2⟩, dif_pos hm]
            exact (hreadU_eq 3 φ3 hφ3m ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ (show 0 ≤ 2 by omega) (show 2 ≤ 3 by omega) hm).symm
          have h_abd : val a b d = (u.onSimplex 3 ⟨φ3, hφ3m⟩).val ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨3, by omega⟩ := by
            have hm : (hornSub n i).mem (mkTri a b d (Nat.le_of_lt hstrict.1) (Nat.le_of_lt (Nat.lt_trans hstrict.2.1 hstrict.2.2))) :=
              ⟨j, hji, fun t => by dsimp [mkTri]; split; exact hja.symm; split; exact hjb.symm; exact hjd.symm⟩
            dsimp only [val]; rw [dif_pos ⟨hstrict.1, Nat.lt_trans hstrict.2.1 hstrict.2.2⟩, dif_pos hm]
            exact (hreadU_eq 3 φ3 hφ3m ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨3, by omega⟩ (show 0 ≤ 1 by omega) (show 1 ≤ 3 by omega) hm).symm
          have h_abc : val a b c = (u.onSimplex 3 ⟨φ3, hφ3m⟩).val ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ := by
            have hm : (hornSub n i).mem (mkTri a b c (Nat.le_of_lt hstrict.1) (Nat.le_of_lt hstrict.2.1)) :=
              ⟨j, hji, fun t => by dsimp [mkTri]; split; exact hja.symm; split; exact hjb.symm; exact hjc.symm⟩
            dsimp only [val]; rw [dif_pos ⟨hstrict.1, hstrict.2.1⟩, dif_pos hm]
            exact (hreadU_eq 3 φ3 hφ3m ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (show 0 ≤ 1 by omega) (show 1 ≤ 2 by omega) hm).symm
          rw [h_bcd, h_acd, h_abd, h_abc]; exact hcc
        · -- Case B: `{a, b, c, d}` contains every `j ≠ i`, so `n = 3` or `n = 4`!
          by_cases hn_eq3 : n = 3
          · -- `a = 0, b = 1, c = 2, d = 3`, `i = 1` or `i = 2`!
            have hdlt := d.isLt
            have ha0 : a = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
            have hb1 : b = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
            have hc2 : c = ⟨2, by omega⟩ := Fin.ext (by dsimp; omega)
            have hd3 : d = ⟨3, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [ha0, hb1, hc2, hd3]
            have hi12 : i.val = 1 ∨ i.val = 2 := by omega
            rcases hi12 with hi1 | hi2
            · -- `i = 1`: `(0, 2, 3)` is NOT in `hornSub 3 i`, the other 3 ARE!
              have hnot : ¬ (hornSub n i).mem (mkTri ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ (by omega) (by omega)) := by
                intro ⟨j, hji, hj⟩
                have hj4 : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 := by omega
                rcases hj4 with h0 | h1 | h2 | h3
                · exact hj ⟨0, by omega⟩ (Fin.ext (by dsimp [mkTri]; omega))
                · exact hji (Fin.ext (by omega))
                · exact hj ⟨1, by omega⟩ (Fin.ext (by dsimp [mkTri]; omega))
                · exact hj ⟨2, by omega⟩ (Fin.ext (by dsimp [mkTri]; omega))
              have hm1 : (hornSub n i).mem (mkTri ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ (by omega) (by omega)) :=
                ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega,
                 fun t => by dsimp [mkTri]; split <;> (try split) <;> (intro h; have := congrArg Fin.val h; dsimp at this; omega)⟩
              have hm2 : (hornSub n i).mem (mkTri ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨3, by omega⟩ (by omega) (by omega)) :=
                ⟨⟨2, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega,
                 fun t => by dsimp [mkTri]; split <;> (try split) <;> (intro h; have := congrArg Fin.val h; dsimp at this; omega)⟩
              have hm3 : (hornSub n i).mem (mkTri ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (by omega) (by omega)) :=
                ⟨⟨3, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega,
                 fun t => by dsimp [mkTri]; split <;> (try split) <;> (intro h; have := congrArg Fin.val h; dsimp at this; omega)⟩
              dsimp only [val]
              rw [dif_pos ⟨by omega, by omega⟩, dif_pos hm1,
                  dif_pos ⟨by omega, by omega⟩, dif_neg hnot, dif_pos hn_eq3, dif_pos hi1,
                  dif_pos ⟨by omega, by omega⟩, dif_pos hm2,
                  dif_pos ⟨by omega, by omega⟩, dif_pos hm3]
              cases readU ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ (by omega) (by omega) hm1 <;>
              cases readU ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨3, by omega⟩ (by omega) (by omega) hm2 <;>
              cases readU ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (by omega) (by omega) hm3 <;> rfl
            · -- `i = 2`: `(0, 1, 3)` is NOT in `hornSub 3 i`, the other 3 ARE!
              have hnot : ¬ (hornSub n i).mem (mkTri ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨3, by omega⟩ (by omega) (by omega)) := by
                intro ⟨j, hji, hj⟩
                have hj4 : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 := by omega
                rcases hj4 with h0 | h1 | h2 | h3
                · exact hj ⟨0, by omega⟩ (Fin.ext (by dsimp [mkTri]; omega))
                · exact hj ⟨1, by omega⟩ (Fin.ext (by dsimp [mkTri]; omega))
                · exact hji (Fin.ext (by omega))
                · exact hj ⟨2, by omega⟩ (Fin.ext (by dsimp [mkTri]; omega))
              have hm1 : (hornSub n i).mem (mkTri ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ (by omega) (by omega)) :=
                ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega,
                 fun t => by dsimp [mkTri]; split <;> (try split) <;> (intro h; have := congrArg Fin.val h; dsimp at this; omega)⟩
              have hm2 : (hornSub n i).mem (mkTri ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ (by omega) (by omega)) :=
                ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega,
                 fun t => by dsimp [mkTri]; split <;> (try split) <;> (intro h; have := congrArg Fin.val h; dsimp at this; omega)⟩
              have hm3 : (hornSub n i).mem (mkTri ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (by omega) (by omega)) :=
                ⟨⟨3, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega,
                 fun t => by dsimp [mkTri]; split <;> (try split) <;> (intro h; have := congrArg Fin.val h; dsimp at this; omega)⟩
              have hi_ne1 : i.val ≠ 1 := by omega
              dsimp only [val]
              rw [dif_pos ⟨by omega, by omega⟩, dif_pos hm1,
                  dif_pos ⟨by omega, by omega⟩, dif_pos hm2,
                  dif_pos ⟨by omega, by omega⟩, dif_neg hnot, dif_pos hn_eq3, dif_neg hi_ne1,
                  dif_pos ⟨by omega, by omega⟩, dif_pos hm3]
              cases readU ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ (by omega) (by omega) hm1 <;>
              cases readU ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ (by omega) (by omega) hm2 <;>
              cases readU ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (by omega) (by omega) hm3 <;> rfl
          · -- `n = 4` (if `n ≥ 5`, there are ≥ 6 vertices so `{a,b,c,d,i}` misses some `j ≠ i`)!
            have hn4 : n = 4 := Decidable.byContradiction fun hne4 => by
              have h5 : 5 ≤ n := by omega
              apply h4in
              -- Pigeonhole on `{0, 1, 2, 3, 4, 5}` vs 5 values `{i, a, b, c, d}`
              by_cases h0 : (0 : Nat) ≠ i.val ∧ 0 ≠ a.val ∧ 0 ≠ b.val ∧ 0 ≠ c.val ∧ 0 ≠ d.val
              · exact ⟨⟨0, by omega⟩, fun h => h0.1 (congrArg Fin.val h),
                  fun h => h0.2.1 (congrArg Fin.val h), fun h => h0.2.2.1 (congrArg Fin.val h),
                  fun h => h0.2.2.2.1 (congrArg Fin.val h), fun h => h0.2.2.2.2 (congrArg Fin.val h)⟩
              · by_cases h1 : (1 : Nat) ≠ i.val ∧ 1 ≠ a.val ∧ 1 ≠ b.val ∧ 1 ≠ c.val ∧ 1 ≠ d.val
                · exact ⟨⟨1, by omega⟩, fun h => h1.1 (congrArg Fin.val h),
                    fun h => h1.2.1 (congrArg Fin.val h), fun h => h1.2.2.1 (congrArg Fin.val h),
                    fun h => h1.2.2.2.1 (congrArg Fin.val h), fun h => h1.2.2.2.2 (congrArg Fin.val h)⟩
                · by_cases h2 : (2 : Nat) ≠ i.val ∧ 2 ≠ a.val ∧ 2 ≠ b.val ∧ 2 ≠ c.val ∧ 2 ≠ d.val
                  · exact ⟨⟨2, by omega⟩, fun h => h2.1 (congrArg Fin.val h),
                      fun h => h2.2.1 (congrArg Fin.val h), fun h => h2.2.2.1 (congrArg Fin.val h),
                      fun h => h2.2.2.2.1 (congrArg Fin.val h), fun h => h2.2.2.2.2 (congrArg Fin.val h)⟩
                  · by_cases h3 : (3 : Nat) ≠ i.val ∧ 3 ≠ a.val ∧ 3 ≠ b.val ∧ 3 ≠ c.val ∧ 3 ≠ d.val
                    · exact ⟨⟨3, by omega⟩, fun h => h3.1 (congrArg Fin.val h),
                        fun h => h3.2.1 (congrArg Fin.val h), fun h => h3.2.2.1 (congrArg Fin.val h),
                        fun h => h3.2.2.2.1 (congrArg Fin.val h), fun h => h3.2.2.2.2 (congrArg Fin.val h)⟩
                    · by_cases h4 : (4 : Nat) ≠ i.val ∧ 4 ≠ a.val ∧ 4 ≠ b.val ∧ 4 ≠ c.val ∧ 4 ≠ d.val
                      · exact ⟨⟨4, by omega⟩, fun h => h4.1 (congrArg Fin.val h),
                          fun h => h4.2.1 (congrArg Fin.val h), fun h => h4.2.2.1 (congrArg Fin.val h),
                          fun h => h4.2.2.2.1 (congrArg Fin.val h), fun h => h4.2.2.2.2 (congrArg Fin.val h)⟩
                      · exact ⟨⟨5, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega,
                          fun h => by have := congrArg Fin.val h; dsimp at this; omega,
                          fun h => by have := congrArg Fin.val h; dsimp at this; omega,
                          fun h => by have := congrArg Fin.val h; dsimp at this; omega,
                          fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
            -- Now `n = 4` and `{a, b, c, d} = Fin 5 \ {i}`!
            -- Sum the cocycle relations of the 4 3-faces of `Fin 5` that contain `i` (all 4 are in `hornSub 4 i`)!
            have hcc3 : ∀ (x y z w : Fin (n + 1)), x.val < y.val → y.val < z.val → z.val < w.val →
                (∃ j : Fin (n + 1), j ≠ i ∧ j ≠ x ∧ j ≠ y ∧ j ≠ z ∧ j ≠ w) →
                xor (xor (val y z w) (val x z w)) (xor (val x y w) (val x y z)) = false := by
              intro x y z w hxy hyz hzw ⟨j, hji, hjx, hjy, hjz, hjw⟩
              let φ3 : MonoMap 3 n := {
                toFun := fun t => if t.val = 0 then x else if t.val = 1 then y else if t.val = 2 then z else w
                monotone := fun {t₁ t₂} h => by
                  by_cases h10 : t₁.val = 0 <;> by_cases h11 : t₁.val = 1 <;> by_cases h12 : t₁.val = 2 <;>
                  by_cases h20 : t₂.val = 0 <;> by_cases h21 : t₂.val = 1 <;> by_cases h22 : t₂.val = 2 <;>
                  simp [h10, h11, h12, h20, h21, h22] <;> omega
              }
              have hφ3m : (hornSub n i).mem φ3 := ⟨j, hji, fun t => by
                dsimp [φ3]; split; exact hjx.symm; split; exact hjy.symm; split; exact hjz.symm; exact hjw.symm⟩
              have hcc := (u.onSimplex 3 ⟨φ3, hφ3m⟩).cocycle ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩
                (show 0 ≤ 1 by omega) (show 1 ≤ 2 by omega) (show 2 ≤ 3 by omega)
              have h1 : val y z w = (u.onSimplex 3 ⟨φ3, hφ3m⟩).val ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ := by
                have hm : (hornSub n i).mem (mkTri y z w (Nat.le_of_lt hyz) (Nat.le_of_lt hzw)) :=
                  ⟨j, hji, fun t => by dsimp [mkTri]; split; exact hjy.symm; split; exact hjz.symm; exact hjw.symm⟩
                dsimp only [val]; rw [dif_pos ⟨hyz, hzw⟩, dif_pos hm]
                exact (hreadU_eq 3 φ3 hφ3m ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ (show 1 ≤ 2 by omega) (show 2 ≤ 3 by omega) hm).symm
              have h2 : val x z w = (u.onSimplex 3 ⟨φ3, hφ3m⟩).val ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ := by
                have hm : (hornSub n i).mem (mkTri x z w (Nat.le_of_lt (Nat.lt_trans hxy hyz)) (Nat.le_of_lt hzw)) :=
                  ⟨j, hji, fun t => by dsimp [mkTri]; split; exact hjx.symm; split; exact hjz.symm; exact hjw.symm⟩
                dsimp only [val]; rw [dif_pos ⟨Nat.lt_trans hxy hyz, hzw⟩, dif_pos hm]
                exact (hreadU_eq 3 φ3 hφ3m ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ (show 0 ≤ 2 by omega) (show 2 ≤ 3 by omega) hm).symm
              have h3 : val x y w = (u.onSimplex 3 ⟨φ3, hφ3m⟩).val ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨3, by omega⟩ := by
                have hm : (hornSub n i).mem (mkTri x y w (Nat.le_of_lt hxy) (Nat.le_of_lt (Nat.lt_trans hyz hzw))) :=
                  ⟨j, hji, fun t => by dsimp [mkTri]; split; exact hjx.symm; split; exact hjy.symm; exact hjw.symm⟩
                dsimp only [val]; rw [dif_pos ⟨hxy, Nat.lt_trans hyz hzw⟩, dif_pos hm]
                exact (hreadU_eq 3 φ3 hφ3m ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨3, by omega⟩ (show 0 ≤ 1 by omega) (show 1 ≤ 3 by omega) hm).symm
              have h4 : val x y z = (u.onSimplex 3 ⟨φ3, hφ3m⟩).val ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ := by
                have hm : (hornSub n i).mem (mkTri x y z (Nat.le_of_lt hxy) (Nat.le_of_lt hyz)) :=
                  ⟨j, hji, fun t => by dsimp [mkTri]; split; exact hjx.symm; split; exact hjy.symm; exact hjz.symm⟩
                dsimp only [val]; rw [dif_pos ⟨hxy, hyz⟩, dif_pos hm]
                exact (hreadU_eq 3 φ3 hφ3m ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (show 0 ≤ 1 by omega) (show 1 ≤ 2 by omega) hm).symm
              rw [h1, h2, h3, h4]; exact hcc
            -- In `Fin 5`, `i ∈ {1, 2, 3}`, and `{a, b, c, d} = Fin 5 \ {i}`!
            have hxor5 : ∀ (t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 : Bool),
                xor (xor t1 t0) (xor t2 t3) = false →
                xor (xor t5 t4) (xor t6 t3) = false →
                xor (xor t8 t7) (xor t6 t2) = false →
                xor (xor t9 t8) (xor t5 t1) = false →
                xor (xor t9 t7) (xor t4 t0) = false := by
              decide
            have hi_vals : i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
            have hia : i ≠ a := fun h => by
              subst h
              -- then `{a, b, c, d}` has 4 elements including `i`, so misses some `j ≠ i`, contradicting `h4in`
              apply h4in
              by_cases h0 : (0 : Nat) ≠ i.val ∧ 0 ≠ b.val ∧ 0 ≠ c.val ∧ 0 ≠ d.val
              · exact ⟨⟨0, by omega⟩, fun h => h0.1 (congrArg Fin.val h), fun h => h0.1 (congrArg Fin.val h),
                  fun h => h0.2.1 (congrArg Fin.val h), fun h => h0.2.2.1 (congrArg Fin.val h),
                  fun h => h0.2.2.2 (congrArg Fin.val h)⟩
              · by_cases h1 : (1 : Nat) ≠ i.val ∧ 1 ≠ b.val ∧ 1 ≠ c.val ∧ 1 ≠ d.val
                · exact ⟨⟨1, by omega⟩, fun h => h1.1 (congrArg Fin.val h), fun h => h1.1 (congrArg Fin.val h),
                    fun h => h1.2.1 (congrArg Fin.val h), fun h => h1.2.2.1 (congrArg Fin.val h),
                    fun h => h1.2.2.2 (congrArg Fin.val h)⟩
                · by_cases h2 : (2 : Nat) ≠ i.val ∧ 2 ≠ b.val ∧ 2 ≠ c.val ∧ 2 ≠ d.val
                  · exact ⟨⟨2, by omega⟩, fun h => h2.1 (congrArg Fin.val h), fun h => h2.1 (congrArg Fin.val h),
                      fun h => h2.2.1 (congrArg Fin.val h), fun h => h2.2.2.1 (congrArg Fin.val h),
                      fun h => h2.2.2.2 (congrArg Fin.val h)⟩
                  · by_cases h3 : (3 : Nat) ≠ i.val ∧ 3 ≠ b.val ∧ 3 ≠ c.val ∧ 3 ≠ d.val
                    · exact ⟨⟨3, by omega⟩, fun h => h3.1 (congrArg Fin.val h), fun h => h3.1 (congrArg Fin.val h),
                        fun h => h3.2.1 (congrArg Fin.val h), fun h => h3.2.2.1 (congrArg Fin.val h),
                        fun h => h3.2.2.2 (congrArg Fin.val h)⟩
                    · exact ⟨⟨4, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega,
                        fun h => by have := congrArg Fin.val h; dsimp at this; omega,
                        fun h => by have := congrArg Fin.val h; dsimp at this; omega,
                        fun h => by have := congrArg Fin.val h; dsimp at this; omega,
                        fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
            have hib : i ≠ b := fun h => by
              subst h; apply h4in
              by_cases h0 : (0 : Nat) ≠ a.val ∧ 0 ≠ i.val ∧ 0 ≠ c.val ∧ 0 ≠ d.val
              · exact ⟨⟨0, by omega⟩, fun h => h0.2.1 (congrArg Fin.val h), fun h => h0.1 (congrArg Fin.val h),
                  fun h => h0.2.1 (congrArg Fin.val h), fun h => h0.2.2.1 (congrArg Fin.val h),
                  fun h => h0.2.2.2 (congrArg Fin.val h)⟩
              · by_cases h1 : (1 : Nat) ≠ a.val ∧ 1 ≠ i.val ∧ 1 ≠ c.val ∧ 1 ≠ d.val
                · exact ⟨⟨1, by omega⟩, fun h => h1.2.1 (congrArg Fin.val h), fun h => h1.1 (congrArg Fin.val h),
                    fun h => h1.2.1 (congrArg Fin.val h), fun h => h1.2.2.1 (congrArg Fin.val h),
                    fun h => h1.2.2.2 (congrArg Fin.val h)⟩
                · by_cases h2 : (2 : Nat) ≠ a.val ∧ 2 ≠ i.val ∧ 2 ≠ c.val ∧ 2 ≠ d.val
                  · exact ⟨⟨2, by omega⟩, fun h => h2.2.1 (congrArg Fin.val h), fun h => h2.1 (congrArg Fin.val h),
                      fun h => h2.2.1 (congrArg Fin.val h), fun h => h2.2.2.1 (congrArg Fin.val h),
                      fun h => h2.2.2.2 (congrArg Fin.val h)⟩
                  · by_cases h3 : (3 : Nat) ≠ a.val ∧ 3 ≠ i.val ∧ 3 ≠ c.val ∧ 3 ≠ d.val
                    · exact ⟨⟨3, by omega⟩, fun h => h3.2.1 (congrArg Fin.val h), fun h => h3.1 (congrArg Fin.val h),
                        fun h => h3.2.1 (congrArg Fin.val h), fun h => h3.2.2.1 (congrArg Fin.val h),
                        fun h => h3.2.2.2 (congrArg Fin.val h)⟩
                    · exact ⟨⟨4, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega,
                        fun h => by have := congrArg Fin.val h; dsimp at this; omega,
                        fun h => by have := congrArg Fin.val h; dsimp at this; omega,
                        fun h => by have := congrArg Fin.val h; dsimp at this; omega,
                        fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
            have hic : i ≠ c := fun h => by
              subst h; apply h4in
              by_cases h0 : (0 : Nat) ≠ a.val ∧ 0 ≠ b.val ∧ 0 ≠ i.val ∧ 0 ≠ d.val
              · exact ⟨⟨0, by omega⟩, fun h => h0.2.2.1 (congrArg Fin.val h), fun h => h0.1 (congrArg Fin.val h),
                  fun h => h0.2.1 (congrArg Fin.val h), fun h => h0.2.2.1 (congrArg Fin.val h),
                  fun h => h0.2.2.2 (congrArg Fin.val h)⟩
              · by_cases h1 : (1 : Nat) ≠ a.val ∧ 1 ≠ b.val ∧ 1 ≠ i.val ∧ 1 ≠ d.val
                · exact ⟨⟨1, by omega⟩, fun h => h1.2.2.1 (congrArg Fin.val h), fun h => h1.1 (congrArg Fin.val h),
                    fun h => h1.2.1 (congrArg Fin.val h), fun h => h1.2.2.1 (congrArg Fin.val h),
                    fun h => h1.2.2.2 (congrArg Fin.val h)⟩
                · by_cases h2 : (2 : Nat) ≠ a.val ∧ 2 ≠ b.val ∧ 2 ≠ i.val ∧ 2 ≠ d.val
                  · exact ⟨⟨2, by omega⟩, fun h => h2.2.2.1 (congrArg Fin.val h), fun h => h2.1 (congrArg Fin.val h),
                      fun h => h2.2.1 (congrArg Fin.val h), fun h => h2.2.2.1 (congrArg Fin.val h),
                      fun h => h2.2.2.2 (congrArg Fin.val h)⟩
                  · by_cases h3 : (3 : Nat) ≠ a.val ∧ 3 ≠ b.val ∧ 3 ≠ i.val ∧ 3 ≠ d.val
                    · exact ⟨⟨3, by omega⟩, fun h => h3.2.2.1 (congrArg Fin.val h), fun h => h3.1 (congrArg Fin.val h),
                        fun h => h3.2.1 (congrArg Fin.val h), fun h => h3.2.2.1 (congrArg Fin.val h),
                        fun h => h3.2.2.2 (congrArg Fin.val h)⟩
                    · exact ⟨⟨4, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega,
                        fun h => by have := congrArg Fin.val h; dsimp at this; omega,
                        fun h => by have := congrArg Fin.val h; dsimp at this; omega,
                        fun h => by have := congrArg Fin.val h; dsimp at this; omega,
                        fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
            have hid : i ≠ d := fun h => by
              subst h; apply h4in
              by_cases h0 : (0 : Nat) ≠ a.val ∧ 0 ≠ b.val ∧ 0 ≠ c.val ∧ 0 ≠ i.val
              · exact ⟨⟨0, by omega⟩, fun h => h0.2.2.2 (congrArg Fin.val h), fun h => h0.1 (congrArg Fin.val h),
                  fun h => h0.2.1 (congrArg Fin.val h), fun h => h0.2.2.1 (congrArg Fin.val h),
                  fun h => h0.2.2.2 (congrArg Fin.val h)⟩
              · by_cases h1 : (1 : Nat) ≠ a.val ∧ 1 ≠ b.val ∧ 1 ≠ c.val ∧ 1 ≠ i.val
                · exact ⟨⟨1, by omega⟩, fun h => h1.2.2.2 (congrArg Fin.val h), fun h => h1.1 (congrArg Fin.val h),
                    fun h => h1.2.1 (congrArg Fin.val h), fun h => h1.2.2.1 (congrArg Fin.val h),
                    fun h => h1.2.2.2 (congrArg Fin.val h)⟩
                · by_cases h2 : (2 : Nat) ≠ a.val ∧ 2 ≠ b.val ∧ 2 ≠ c.val ∧ 2 ≠ i.val
                  · exact ⟨⟨2, by omega⟩, fun h => h2.2.2.2 (congrArg Fin.val h), fun h => h2.1 (congrArg Fin.val h),
                      fun h => h2.2.1 (congrArg Fin.val h), fun h => h2.2.2.1 (congrArg Fin.val h),
                      fun h => h2.2.2.2 (congrArg Fin.val h)⟩
                  · by_cases h3 : (3 : Nat) ≠ a.val ∧ 3 ≠ b.val ∧ 3 ≠ c.val ∧ 3 ≠ i.val
                    · exact ⟨⟨3, by omega⟩, fun h => h3.2.2.2 (congrArg Fin.val h), fun h => h3.1 (congrArg Fin.val h),
                        fun h => h3.2.1 (congrArg Fin.val h), fun h => h3.2.2.1 (congrArg Fin.val h),
                        fun h => h3.2.2.2 (congrArg Fin.val h)⟩
                    · exact ⟨⟨4, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega,
                        fun h => by have := congrArg Fin.val h; dsimp at this; omega,
                        fun h => by have := congrArg Fin.val h; dsimp at this; omega,
                        fun h => by have := congrArg Fin.val h; dsimp at this; omega,
                        fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
            -- Now `i` lies strictly between two of `{a, b, c, d}` (since `a = 0, d = 4` and `i ∈ {1, 2, 3}`):
            rcases hi_vals with hi1 | hi2 | hi3
            · -- `a < i < b < c < d`: apply `hxor5` to the 4 3-faces `(i,b,c,d)`, `(a,i,c,d)`, `(a,i,b,d)`, `(a,i,b,c)`!
              have hia' : a.val < i.val := by have := a.isLt; have := hia; have : a.val ≠ i.val := fun h => hia (Fin.ext h.symm); omega
              have hib' : i.val < b.val := by have := d.isLt; have : b.val ≠ i.val := fun h => hib (Fin.ext h.symm); omega
              have f1 := hcc3 i b c d hib' hstrict.2.1 hstrict.2.2
                ⟨a, hia.symm, hia.symm, fun h => by have := congrArg Fin.val h; omega, fun h => by have := congrArg Fin.val h; omega, fun h => by have := congrArg Fin.val h; omega⟩
              have f2 := hcc3 a i c d hia' (Nat.lt_trans hib' hstrict.2.1) hstrict.2.2
                ⟨b, hib.symm, fun h => by have := congrArg Fin.val h; omega, hib.symm, fun h => by have := congrArg Fin.val h; omega, fun h => by have := congrArg Fin.val h; omega⟩
              have f3 := hcc3 a i b d hia' hib' (Nat.lt_trans hstrict.2.1 hstrict.2.2)
                ⟨c, hic.symm, fun h => by have := congrArg Fin.val h; omega, hic.symm, fun h => by have := congrArg Fin.val h; omega, fun h => by have := congrArg Fin.val h; omega⟩
              have f4 := hcc3 a i b c hia' hib' hstrict.2.1
                ⟨d, hid.symm, fun h => by have := congrArg Fin.val h; omega, hid.symm, fun h => by have := congrArg Fin.val h; omega, fun h => by have := congrArg Fin.val h; omega⟩
              exact hxor5 (val a b c) (val i b c) (val a i c) (val a i b)
                (val a b d) (val i b d) (val a i d) (val a c d) (val i c d) (val b c d) f4 f3 f2 f1
            · -- `a < b < i < c < d`: 4 3-faces `(b,i,c,d)`, `(a,i,c,d)`, `(a,b,i,d)`, `(a,b,i,c)`
              have hbi' : b.val < i.val := by have := d.isLt; have : b.val ≠ i.val := fun h => hib (Fin.ext h.symm); have : a.val ≠ i.val := fun h => hia (Fin.ext h.symm); omega
              have hic' : i.val < c.val := by have := d.isLt; have : c.val ≠ i.val := fun h => hic (Fin.ext h.symm); omega
              have f1 := hcc3 b i c d hbi' hic' hstrict.2.2
                ⟨a, hia.symm, fun h => by have := congrArg Fin.val h; omega, hia.symm, fun h => by have := congrArg Fin.val h; omega, fun h => by have := congrArg Fin.val h; omega⟩
              have f2 := hcc3 a i c d (Nat.lt_trans hstrict.1 hbi') hic' hstrict.2.2
                ⟨b, hib.symm, fun h => by have := congrArg Fin.val h; omega, hib.symm, fun h => by have := congrArg Fin.val h; omega, fun h => by have := congrArg Fin.val h; omega⟩
              have f3 := hcc3 a b i d hstrict.1 hbi' (Nat.lt_trans hic' hstrict.2.2)
                ⟨c, hic.symm, fun h => by have := congrArg Fin.val h; omega, fun h => by have := congrArg Fin.val h; omega, hic.symm, fun h => by have := congrArg Fin.val h; omega⟩
              have f4 := hcc3 a b i c hstrict.1 hbi' hic'
                ⟨d, hid.symm, fun h => by have := congrArg Fin.val h; omega, fun h => by have := congrArg Fin.val h; omega, hid.symm, fun h => by have := congrArg Fin.val h; omega⟩
              have hxor5' : ∀ (t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 : Bool),
                  xor (xor t1 t2) (xor t0 t3) = false →
                  xor (xor t5 t6) (xor t4 t3) = false →
                  xor (xor t8 t7) (xor t6 t2) = false →
                  xor (xor t8 t9) (xor t5 t1) = false →
                  xor (xor t9 t7) (xor t4 t0) = false := by decide
              exact hxor5' (val a b c) (val b i c) (val a i c) (val a b i)
                (val a b d) (val b i d) (val a i d) (val a c d) (val i c d) (val b c d) f4 f3 f2 f1
            · -- `a < b < c < i < d`: 4 3-faces `(b,c,i,d)`, `(a,c,i,d)`, `(a,b,i,d)`, `(a,b,c,i)`
              have hci' : c.val < i.val := by have := d.isLt; have : c.val ≠ i.val := fun h => hic (Fin.ext h.symm); have : b.val ≠ i.val := fun h => hib (Fin.ext h.symm); have : a.val ≠ i.val := fun h => hia (Fin.ext h.symm); omega
              have hid' : i.val < d.val := by have := d.isLt; have : d.val ≠ i.val := fun h => hid (Fin.ext h.symm); omega
              have f1 := hcc3 b c i d hstrict.2.1 hci' hid'
                ⟨a, hia.symm, fun h => by have := congrArg Fin.val h; omega, fun h => by have := congrArg Fin.val h; omega, hia.symm, fun h => by have := congrArg Fin.val h; omega⟩
              have f2 := hcc3 a c i d (Nat.lt_trans hstrict.1 hstrict.2.1) hci' hid'
                ⟨b, hib.symm, fun h => by have := congrArg Fin.val h; omega, fun h => by have := congrArg Fin.val h; omega, hib.symm, fun h => by have := congrArg Fin.val h; omega⟩
              have f3 := hcc3 a b i d hstrict.1 (Nat.lt_trans hstrict.2.1 hci') hid'
                ⟨c, hic.symm, fun h => by have := congrArg Fin.val h; omega, fun h => by have := congrArg Fin.val h; omega, hic.symm, fun h => by have := congrArg Fin.val h; omega⟩
              have f4 := hcc3 a b c i hstrict.1 hstrict.2.1 hci'
                ⟨d, hid.symm, fun h => by have := congrArg Fin.val h; omega, fun h => by have := congrArg Fin.val h; omega, fun h => by have := congrArg Fin.val h; omega, hid.symm⟩
              have hxor5'' : ∀ (t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 : Bool),
                  xor (xor t1 t2) (xor t3 t0) = false →
                  xor (xor t5 t6) (xor t4 t3) = false →
                  xor (xor t8 t6) (xor t7 t2) = false →
                  xor (xor t8 t5) (xor t9 t1) = false →
                  xor (xor t9 t7) (xor t4 t0) = false := by decide
              exact hxor5'' (val a b c) (val b c i) (val a c i) (val a b i)
                (val a b d) (val b i d) (val a i d) (val a c d) (val c i d) (val b c d) f4 f3 f2 f1
      · -- Degenerate 4-tuple: `a = b ∨ b = c ∨ c = d` -> two pairs cancel in `xor`!
        have hdeg : a = b ∨ b = c ∨ c = d := by
          rcases Nat.eq_or_lt_of_le hab with e1 | l1
          · exact Or.inl (Fin.ext e1)
          · rcases Nat.eq_or_lt_of_le hbc with e2 | l2
            · exact Or.inr (Or.inl (Fin.ext e2))
            · rcases Nat.eq_or_lt_of_le hcd with e3 | l3
              · exact Or.inr (Or.inr (Fin.ext e3))
              · exact False.elim (hstrict ⟨l1, l2, l3⟩)
        rcases hdeg with rfl | rfl | rfl
        · have h1 : val a a d = false := by dsimp [val]; rw [dif_neg (by omega)]
          have h2 : val a a c = false := by dsimp [val]; rw [dif_neg (by omega)]
          rw [h1, h2]; cases val a c d <;> rfl
        · have h1 : val b b d = false := by dsimp [val]; rw [dif_neg (by omega)]
          have h2 : val a b b = false := by dsimp [val]; rw [dif_neg (by omega)]
          rw [h1, h2]; cases val a b d <;> rfl
        · have h1 : val b c c = false := by dsimp [val]; rw [dif_neg (by omega)]
          have h2 : val a c c = false := by dsimp [val]; rw [dif_neg (by omega)]
          rw [h1, h2]; cases val a b c <;> rfl
    let σ : K2Simplex n := {
      val := val
      deg := fun a b c h => by dsimp only [val]; rw [dif_neg h]
      cocycle := hval_cocycle
    }
    refine ⟨{ onSimplex := fun _ φ => k2SSet.map φ σ, natural := fun _ _ => rfl }, ?_, ?_⟩
    · apply ssetHom_ext; intro k ⟨φ, hφ⟩
      apply k2Simplex_ext; intro a b c
      dsimp only [ssetComp, SSetSub.incl, k2SSet, σ]
      by_cases hlt : a.val < b.val ∧ b.val < c.val
      · by_cases hflt : (φ.toFun a).val < (φ.toFun b).val ∧ (φ.toFun b).val < (φ.toFun c).val
        · have hm : (hornSub n i).mem (mkTri (φ.toFun a) (φ.toFun b) (φ.toFun c)
              (Nat.le_of_lt hflt.1) (Nat.le_of_lt hflt.2)) := by
            obtain ⟨j, hji, hj⟩ := hφ
            exact ⟨j, hji, fun t => by dsimp [mkTri]; split; exact hj a; split; exact hj b; exact hj c⟩
          dsimp only [val]; rw [dif_pos hflt, dif_pos hm]
          exact (hreadU_eq k φ hφ a b c (Nat.le_of_lt hlt.1) (Nat.le_of_lt hlt.2) hm).symm
        · dsimp only [val]; rw [dif_neg hflt]
          -- `φ` collapses two of `{a, b, c}`, so `u` gives `false`!
          have hcol : (φ.toFun a) = (φ.toFun b) ∨ (φ.toFun b) = (φ.toFun c) := by
            have h1 := φ.monotone (Nat.le_of_lt hlt.1)
            have h2 := φ.monotone (Nat.le_of_lt hlt.2)
            rcases Nat.eq_or_lt_of_le h1 with e1 | l1
            · left; exact Fin.ext e1
            · rcases Nat.eq_or_lt_of_le h2 with e2 | l2
              · right; exact Fin.ext e2
              · exact False.elim (hflt ⟨l1, l2⟩)
          obtain ⟨j, hji, hj⟩ := hφ
          have hm : (hornSub n i).mem (mkTri (φ.toFun a) (φ.toFun b) (φ.toFun c)
              (φ.monotone (Nat.le_of_lt hlt.1)) (φ.monotone (Nat.le_of_lt hlt.2))) :=
            ⟨j, hji, fun t => by dsimp [mkTri]; split; exact hj a; split; exact hj b; exact hj c⟩
          rw [hreadU_eq k φ ⟨j, hji, hj⟩ a b c (Nat.le_of_lt hlt.1) (Nat.le_of_lt hlt.2) hm]
          rcases hcol with hab | hbc
          · let φ1 : MonoMap 1 n := {
              toFun := fun t => if t.val = 0 then φ.toFun a else φ.toFun c
              monotone := fun {t₁ t₂} h => by
                by_cases h1 : t₁.val = 0 <;> by_cases h2 : t₂.val = 0 <;> simp [h1, h2]
                · exact φ.monotone (Nat.le_of_lt (Nat.lt_trans hlt.1 hlt.2))
                · omega
            }
            let s : MonoMap 2 1 := {
              toFun := fun t => if t.val ≤ 1 then ⟨0, by omega⟩ else ⟨1, by omega⟩
              monotone := fun {t₁ t₂} h => by
                by_cases h1 : t₁.val ≤ 1 <;> by_cases h2 : t₂.val ≤ 1 <;> simp [h1, h2] <;> omega
            }
            have hcomp : monoComp φ1 s = mkTri (φ.toFun a) (φ.toFun b) (φ.toFun c)
                (φ.monotone (Nat.le_of_lt hlt.1)) (φ.monotone (Nat.le_of_lt hlt.2)) := by
              dsimp [monoComp, φ1, s, mkTri]; congr 1; funext t
              by_cases h0 : t.val = 0 <;> by_cases h1 : t.val = 1 <;> simp [h0, h1, hab]
              have : ¬ t.val ≤ 1 := by omega
              simp [this]
            have hφ1m : (hornSub n i).mem φ1 := ⟨j, hji, fun t => by dsimp [φ1]; split; exact hj a; exact hj c⟩
            have hnat := u.natural s ⟨φ1, hφ1m⟩
            have hsub : (hornSub n i).toSSet.map s ⟨φ1, hφ1m⟩ = ⟨_, hm⟩ := Subtype.ext hcomp
            rw [hsub] at hnat
            have hv := congrArg (fun x : K2Simplex 2 => x.val ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩) hnat
            exact (hv.trans ((u.onSimplex 1 ⟨φ1, hφ1m⟩).deg _ _ _ (by dsimp [s]; omega))).symm
          · let φ1 : MonoMap 1 n := {
              toFun := fun t => if t.val = 0 then φ.toFun a else φ.toFun b
              monotone := fun {t₁ t₂} h => by
                by_cases h1 : t₁.val = 0 <;> by_cases h2 : t₂.val = 0 <;> simp [h1, h2]
                · exact φ.monotone (Nat.le_of_lt hlt.1)
                · omega
            }
            let s : MonoMap 2 1 := {
              toFun := fun t => if t.val = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩
              monotone := fun {t₁ t₂} h => by
                by_cases h1 : t₁.val = 0 <;> by_cases h2 : t₂.val = 0 <;> simp [h1, h2] <;> omega
            }
            have hcomp : monoComp φ1 s = mkTri (φ.toFun a) (φ.toFun b) (φ.toFun c)
                (φ.monotone (Nat.le_of_lt hlt.1)) (φ.monotone (Nat.le_of_lt hlt.2)) := by
              dsimp [monoComp, φ1, s, mkTri]; congr 1; funext t
              by_cases h0 : t.val = 0 <;> by_cases h1 : t.val = 1 <;> simp [h0, h1, hbc]
            have hφ1m : (hornSub n i).mem φ1 := ⟨j, hji, fun t => by dsimp [φ1]; split; exact hj a; exact hj b⟩
            have hnat := u.natural s ⟨φ1, hφ1m⟩
            have hsub : (hornSub n i).toSSet.map s ⟨φ1, hφ1m⟩ = ⟨_, hm⟩ := Subtype.ext hcomp
            rw [hsub] at hnat
            have hv := congrArg (fun x : K2Simplex 2 => x.val ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩) hnat
            exact (hv.trans ((u.onSimplex 1 ⟨φ1, hφ1m⟩).deg _ _ _ (by dsimp [s]; omega))).symm
      · have hdeg1 : ¬ ((φ.toFun a).val < (φ.toFun b).val ∧ (φ.toFun b).val < (φ.toFun c).val) :=
          fun ⟨h1, h2⟩ => hlt ⟨
            Nat.lt_of_not_ge (fun hge => Nat.not_lt_of_ge (φ.monotone hge) h1),
            Nat.lt_of_not_ge (fun hge => Nat.not_lt_of_ge (φ.monotone hge) h2)⟩
        dsimp only [val]; rw [dif_neg hdeg1]
        exact ((u.onSimplex k ⟨φ, hφ⟩).deg a b c hlt).symm
    · apply ssetHom_ext; intro _ _; exact ptSSet_eq _ _

private def k2ConstZero (K : SSet) : SSetHom K k2SSet where
  onSimplex := fun k _ => k2Zero k
  natural := fun _ _ => rfl

private theorem part2 :
    ∃ (X S : SSet) (q : SSetHom X S)
        (h : SSetHom (ssetProd (stdSimplex 1) (rightCone ptSSet)) X),
      IsInnerFibration q ∧
      let P := ssetProd (stdSimplex 1) (rightCone ptSSet)
      let A := joinInProdSub 1 ptSSet
      let B := cylBoundarySub 1 ptSSet
      let θ := sliceRelMap B q h
      let θ' := sliceRelMap (A.restrict B) q (ssetComp A.incl h)
      ∀ (u : SSetHom (sliceSSet h) (sliceSSet (ssetComp A.incl h)))
        (v : SSetHom
          (pullbackSSet (slicePost (ssetComp B.incl h) q) (slicePre B.incl (ssetComp h q)))
          (pullbackSSet
            (slicePost (ssetComp (A.restrict B).incl (ssetComp A.incl h)) q)
            (slicePre (A.restrict B).incl (ssetComp (ssetComp A.incl h) q)))),
        ¬ IsPullbackSquare θ θ' u v := by
  let P := ssetProd (stdSimplex 1) (rightCone ptSSet)
  let A := joinInProdSub 1 ptSSet
  let B := cylBoundarySub 1 ptSSet
  let h : SSetHom P k2SSet := k2ConstZero P
  refine ⟨k2SSet, ptSSet, toPt k2SSet, h, k2_isInnerFibration, ?_⟩
  dsimp only
  intro u v hpb
  let θ := sliceRelMap B (toPt k2SSet) h
  let θ' := sliceRelMap (A.restrict B) (toPt k2SSet) (ssetComp A.incl h)
  -- Helper: any 0-simplex `α` of `sliceSSet h` is uniquely determined by `θ.onSimplex 0 α` (in fact `θ` is injective on 0-simplices!)
  -- Even simpler: let `y₀ := θ.onSimplex 0 α₀` where `α₀` is the constant-zero 0-simplex!
  let α₀ : (sliceSSet h).simplex 0 := ⟨k2ConstZero (ssetJoin P (stdSimplex 0)), by apply ssetHom_ext; intro _ _; rfl⟩
  let y₀ := θ.onSimplex 0 α₀
  -- Step 1: Every `w : (sliceSSet h).simplex 0` with `θ.onSimplex 0 w = y₀` satisfies `w = α₀`!
  have hθ_inj : ∀ w : (sliceSSet h).simplex 0, θ.onSimplex 0 w = y₀ → w = α₀ := by
    intro w hw
    apply Subtype.ext; apply ssetHom_ext; intro k x
    apply k2Simplex_ext; intro a b c
    by_cases hlt : a.val < b.val ∧ b.val < c.val
    · -- Pull back `x` along `mkTri a b c : MonoMap 2 k` to reduce to `k = 2, a = 0, b = 1, c = 2`!
      let φ : MonoMap 2 k := {
        toFun := fun t => if t.val = 0 then a else if t.val = 1 then b else c
        monotone := fun {t₁ t₂} hm => by
          by_cases h10 : t₁.val = 0 <;> by_cases h11 : t₁.val = 1 <;>
          by_cases h20 : t₂.val = 0 <;> by_cases h21 : t₂.val = 1 <;>
          simp [h10, h11, h20, h21] <;> omega
      }
      have hnat := w.1.natural φ x
      have hv := congrArg (fun s : K2Simplex 2 => s.val ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩) hnat
      -- So `(w.1.onSimplex k x).val a b c = (w.1.onSimplex 2 ((ssetJoin P (stdSimplex 0)).map φ x)).val 0 1 2`
      suffices h2 : ∀ z : (ssetJoin P (stdSimplex 0)).simplex 2,
          (w.1.onSimplex 2 z).val ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ = false by
        exact hv.symm.trans (h2 _)
      intro z
      have hB0 : ∀ (m : Nat) (zb : (ssetJoin B.toSSet (stdSimplex 0)).simplex m),
          w.1.onSimplex m ((joinMapHom B.incl (ssetId (stdSimplex 0))).onSimplex m zb) = k2Zero m := by
        intro m zb
        have h1 := congrArg (fun p => p.1.1.1.onSimplex m zb) hw
        exact h1
      cases z with
      | inl p =>
        have h1 := congrArg (fun φ' : SSetHom P k2SSet => φ'.onSimplex 2 p) w.2
        dsimp only [ssetComp, joinInl] at h1
        rw [h1]; rfl
      | inr d =>
        have h1 := hB0 2 (.inr d)
        dsimp only [joinMapHom, ssetId] at h1
        rw [h1]; rfl
      | mid i j hij p d =>
        by_cases hj : j = 0
        · subst hj
          have hi1 : i = 1 := by omega
          subst hi1
          -- `p : P.simplex 1`! Check whether `p ∈ B`:
          by_cases hpB : B.mem p
          · have h1 := hB0 2 (.mid 1 0 rfl ⟨p, hpB⟩ d)
            dsimp only [joinMapHom, ssetId, SSetSub.incl] at h1
            rw [h1]; rfl
          · -- `p ∉ B`: so `p.1` hits both `0` and `1` (hence `p.1 = monoId 1`), and `p.2` is NOT `.inl`!
            -- So `p.2` is either `.inr _` (i.e. `((0,∞), (1,∞))`) or `.mid 0 0 rfl _ _` (i.e. `((0,y), (1,∞))`)!
            have hp1_0 : (p.1.toFun ⟨0, by omega⟩).val = 0 := Decidable.byContradiction fun hne => by
              apply hpB; right; refine ⟨⟨0, by omega⟩, fun t ht => ?_⟩
              have := p.1.monotone (show (⟨0, by omega⟩ : Fin 2).val ≤ t.val by dsimp; omega)
              have := congrArg Fin.val ht; dsimp at this; omega
            have hp1_1 : (p.1.toFun ⟨1, by omega⟩).val = 1 := Decidable.byContradiction fun hne => by
              apply hpB; right; refine ⟨⟨1, by omega⟩, fun t ht => ?_⟩
              have := p.1.monotone (show t.val ≤ (⟨1, by omega⟩ : Fin 2).val by dsimp; omega)
              have := congrArg Fin.val ht; dsimp at this; omega
            -- First show `((0,y), (1,∞))` gives `false` via the 3-simplex `(τ, ∞')` where `τ = ((0,y), (1,y), (1,∞))`!
            let e_diag : P.simplex 1 := (
              monoId 1,
              .mid 0 0 rfl (monoId 0) (monoId 0))
            have he_diag : (w.1.onSimplex 2 (.mid 1 0 rfl e_diag (monoId 0))).val ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ = false := by
              let τ : P.simplex 2 := (
                { toFun := fun t => if t.val = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩
                  monotone := fun {t₁ t₂} hm => by by_cases h1 : t₁.val = 0 <;> by_cases h2 : t₂.val = 0 <;> simp [h1, h2] <;> omega },
                .mid 1 0 rfl { toFun := fun _ => ⟨0, by omega⟩, monotone := fun _ => Nat.le_refl 0 } (monoId 0))
              have hcc := (w.1.onSimplex 3 (.mid 2 0 rfl τ (monoId 0))).cocycle
                ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ (show 0 ≤ 1 by omega) (show 1 ≤ 2 by omega) (show 2 ≤ 3 by omega)
              let d0 : MonoMap 2 3 := { toFun := fun t => ⟨t.val + 1, by have := t.isLt; omega⟩, monotone := fun h => by dsimp; omega }
              let d1 : MonoMap 2 3 := {
                toFun := fun t => if t.val = 0 then ⟨0, by omega⟩ else ⟨t.val + 1, by have := t.isLt; omega⟩
                monotone := fun {t₁ t₂} h => by by_cases h1 : t₁.val = 0 <;> by_cases h2 : t₂.val = 0 <;> simp [h1, h2] <;> omega
              }
              let d2 : MonoMap 2 3 := {
                toFun := fun t => if t.val ≤ 1 then ⟨t.val, by have := t.isLt; omega⟩ else ⟨3, by omega⟩
                monotone := fun {t₁ t₂} h => by by_cases h1 : t₁.val ≤ 1 <;> by_cases h2 : t₂.val ≤ 1 <;> simp [h1, h2] <;> omega
              }
              let d3 : MonoMap 2 3 := { toFun := fun t => ⟨t.val, by have := t.isLt; omega⟩, monotone := fun h => h }
              have hf3 : (w.1.onSimplex 3 (.mid 2 0 rfl τ (monoId 0))).val ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ = false := by
                have hn := congrArg (fun s : K2Simplex 2 => s.val ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩) (w.1.natural d3 (.mid 2 0 rfl τ (monoId 0)))
                have hmap : (ssetJoin P (stdSimplex 0)).map d3 (.mid 2 0 rfl τ (monoId 0)) = .inl τ := by
                  have h1 : (ssetJoin P (stdSimplex 0)).map d3 (.mid 2 0 rfl τ (monoId 0)) = .inl (P.map (monoId 2) τ) := rfl
                  rw [h1, P.map_id]
                rw [hmap] at hn
                have h1 := congrArg (fun φ' : SSetHom P k2SSet => (φ'.onSimplex 2 τ).val ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩) w.2
                dsimp only [ssetComp, joinInl] at h1
                exact hn.symm.trans h1
              have hf0 : (w.1.onSimplex 3 (.mid 2 0 rfl τ (monoId 0))).val ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ = false := by
                have hn := congrArg (fun s : K2Simplex 2 => s.val ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩) (w.1.natural d0 (.mid 2 0 rfl τ (monoId 0)))
                let p0 : P.simplex 1 := ({ toFun := fun _ => ⟨1, by omega⟩, monotone := fun _ => Nat.le_refl _ },
                  .mid 0 0 rfl (monoId 0) (monoId 0))
                have hp0B : B.mem p0 := Or.inr ⟨⟨0, by omega⟩, fun _ h => by have := congrArg Fin.val h; dsimp [p0] at this; omega⟩
                have hmap : (ssetJoin P (stdSimplex 0)).map d0 (.mid 2 0 rfl τ (monoId 0)) =
                    (joinMapHom B.incl (ssetId (stdSimplex 0))).onSimplex 2 (.mid 1 0 rfl ⟨p0, hp0B⟩ (monoId 0)) := by
                  dsimp only [ssetJoin, joinMap, joinMapHom, ssetId, SSetSub.incl]
                  have hcut : cutCount d0 2 = 2 := rfl
                  rw [dif_neg (by omega), dif_neg (by omega)]
                  dsimp only [P, ssetProd, rightCone, ssetJoin, joinMap, stdSimplex, monoComp, τ, p0]
                  congr 1
                  · apply Prod.ext
                    · exact monoMap_ext (fun t => match t with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
                    · rw [dif_neg (by change 1 ≠ 0; omega), dif_neg (by change 1 ≠ 2; omega)]; exact rightCone_mid_eq
                  · exact ptSSet_eq _ _
                rw [hmap, hB0 2 (.mid 1 0 rfl ⟨p0, hp0B⟩ (monoId 0))] at hn; exact hn.symm
              have hf2 : (w.1.onSimplex 3 (.mid 2 0 rfl τ (monoId 0))).val ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨3, by omega⟩ = false := by
                have hn := congrArg (fun s : K2Simplex 2 => s.val ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩) (w.1.natural d2 (.mid 2 0 rfl τ (monoId 0)))
                let p2 : P.simplex 1 := (monoId 1, .inl { toFun := fun _ => ⟨0, by omega⟩, monotone := fun _ => Nat.le_refl 0 })
                have hp2B : B.mem p2 := Or.inl ⟨{ toFun := fun _ => ⟨0, by omega⟩, monotone := fun _ => Nat.le_refl 0 }, rfl⟩
                have hmap : (ssetJoin P (stdSimplex 0)).map d2 (.mid 2 0 rfl τ (monoId 0)) =
                    (joinMapHom B.incl (ssetId (stdSimplex 0))).onSimplex 2 (.mid 1 0 rfl ⟨p2, hp2B⟩ (monoId 0)) := by
                  dsimp only [ssetJoin, joinMap, joinMapHom, ssetId, SSetSub.incl]
                  have hcut : cutCount d2 2 = 2 := rfl
                  rw [dif_neg (by omega), dif_neg (by omega)]
                  dsimp only [P, ssetProd, rightCone, ssetJoin, joinMap, stdSimplex, monoComp, τ, p2]
                  congr 1
                  · apply Prod.ext
                    · exact monoMap_ext (fun t => match t with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
                    · rfl
                  · exact ptSSet_eq _ _
                rw [hmap, hB0 2 (.mid 1 0 rfl ⟨p2, hp2B⟩ (monoId 0))] at hn; exact hn.symm
              have hf1 : (w.1.onSimplex 3 (.mid 2 0 rfl τ (monoId 0))).val ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ =
                  (w.1.onSimplex 2 (.mid 1 0 rfl e_diag (monoId 0))).val ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ := by
                have hn := congrArg (fun s : K2Simplex 2 => s.val ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩) (w.1.natural d1 (.mid 2 0 rfl τ (monoId 0)))
                have hmap : (ssetJoin P (stdSimplex 0)).map d1 (.mid 2 0 rfl τ (monoId 0)) = .mid 1 0 rfl e_diag (monoId 0) := by
                  dsimp only [ssetJoin, joinMap]
                  have hcut : cutCount d1 2 = 2 := rfl
                  rw [dif_neg (by omega), dif_neg (by omega)]
                  dsimp only [P, ssetProd, rightCone, ssetJoin, joinMap, stdSimplex, monoComp, τ, e_diag]
                  congr 1
                  · apply Prod.ext
                    · exact monoMap_ext (fun t => match t with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
                    · rw [dif_neg (by change 1 ≠ 0; omega), dif_neg (by change 1 ≠ 2; omega)]; exact rightCone_mid_eq
                  · exact ptSSet_eq _ _
                rw [hmap] at hn; exact hn.symm
              rw [hf0, hf1, hf2, hf3] at hcc
              cases hv : (w.1.onSimplex 2 (.mid 1 0 rfl e_diag (monoId 0))).val ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
              · rfl
              · rw [hv] at hcc; cases hcc
            -- Now case split on `p.2`:
            have hd_eq : d = monoId 0 := ptSSet_eq d (monoId 0)
            subst hd_eq
            have hp1_eq : p.1 = monoId 1 := by
              cases p with | mk p1 p2 =>
              dsimp only at hp1_0 hp1_1 ⊢
              cases p1 with | mk fn hm =>
              dsimp only [monoId]; congr 1; funext t
              by_cases h0 : t.val = 0
              · have ht : t = ⟨0, by omega⟩ := Fin.ext h0; rw [ht]; exact Fin.ext hp1_0
              · have ht : t = ⟨1, by omega⟩ := Fin.ext (by have := t.isLt; dsimp; omega); rw [ht]; exact Fin.ext hp1_1
            cases p with | mk p1 p2 =>
            dsimp only at hp1_eq hpB; subst hp1_eq
            cases p2 with
            | inl y => exact False.elim (hpB (Or.inl ⟨y, rfl⟩))
            | mid i2 j2 hij2 a2 b2 =>
              have hi2 : i2 = 0 := by omega
              have hj2 : j2 = 0 := by omega
              subst hi2; subst hj2
              have ha2 : a2 = monoId 0 := ptSSet_eq a2 (monoId 0)
              have hb2 : b2 = monoId 0 := ptSSet_eq b2 (monoId 0)
              subst ha2; subst hb2
              exact he_diag
            | inr b2 =>
              have hb2 : b2 = { toFun := fun _ => ⟨0, by omega⟩, monotone := fun _ => Nat.le_refl 0 } := ptSSet_eq b2 _
              rw [hb2]
              -- Use the 3-simplex `(σ₁, ∞')` where `σ₁ = ((0,y), (0,∞), (1,∞))`!
              let σ₁ : P.simplex 2 := (
                { toFun := fun t => if t.val ≤ 1 then ⟨0, by omega⟩ else ⟨1, by omega⟩
                  monotone := fun {t₁ t₂} hm => by by_cases h1 : t₁.val ≤ 1 <;> by_cases h2 : t₂.val ≤ 1 <;> simp [h1, h2] <;> omega },
                .mid 0 1 rfl (monoId 0) { toFun := fun _ => ⟨0, by omega⟩, monotone := fun _ => Nat.le_refl 0 })
              have hcc := (w.1.onSimplex 3 (.mid 2 0 rfl σ₁ (monoId 0))).cocycle
                ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ (show 0 ≤ 1 by omega) (show 1 ≤ 2 by omega) (show 2 ≤ 3 by omega)
              let d0 : MonoMap 2 3 := { toFun := fun t => ⟨t.val + 1, by have := t.isLt; omega⟩, monotone := fun h => by dsimp; omega }
              let d1 : MonoMap 2 3 := {
                toFun := fun t => if t.val = 0 then ⟨0, by omega⟩ else ⟨t.val + 1, by have := t.isLt; omega⟩
                monotone := fun {t₁ t₂} h => by by_cases h1 : t₁.val = 0 <;> by_cases h2 : t₂.val = 0 <;> simp [h1, h2] <;> omega
              }
              let d2 : MonoMap 2 3 := {
                toFun := fun t => if t.val ≤ 1 then ⟨t.val, by have := t.isLt; omega⟩ else ⟨3, by omega⟩
                monotone := fun {t₁ t₂} h => by by_cases h1 : t₁.val ≤ 1 <;> by_cases h2 : t₂.val ≤ 1 <;> simp [h1, h2] <;> omega
              }
              let d3 : MonoMap 2 3 := { toFun := fun t => ⟨t.val, by have := t.isLt; omega⟩, monotone := fun h => h }
              have hf3 : (w.1.onSimplex 3 (.mid 2 0 rfl σ₁ (monoId 0))).val ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ = false := by
                have hn := congrArg (fun s : K2Simplex 2 => s.val ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩) (w.1.natural d3 (.mid 2 0 rfl σ₁ (monoId 0)))
                have hmap : (ssetJoin P (stdSimplex 0)).map d3 (.mid 2 0 rfl σ₁ (monoId 0)) = .inl σ₁ := by
                  have h1 : (ssetJoin P (stdSimplex 0)).map d3 (.mid 2 0 rfl σ₁ (monoId 0)) = .inl (P.map (monoId 2) σ₁) := rfl
                  rw [h1, P.map_id]
                rw [hmap] at hn
                have h1 := congrArg (fun φ' : SSetHom P k2SSet => (φ'.onSimplex 2 σ₁).val ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩) w.2
                dsimp only [ssetComp, joinInl] at h1
                exact hn.symm.trans h1
              have hf2 : (w.1.onSimplex 3 (.mid 2 0 rfl σ₁ (monoId 0))).val ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨3, by omega⟩ = false := by
                have hn := congrArg (fun s : K2Simplex 2 => s.val ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩) (w.1.natural d2 (.mid 2 0 rfl σ₁ (monoId 0)))
                let p2 : P.simplex 1 := ({ toFun := fun _ => ⟨0, by omega⟩, monotone := fun _ => Nat.le_refl 0 },
                  .mid 0 0 rfl (monoId 0) (monoId 0))
                have hp2B : B.mem p2 := Or.inr ⟨⟨1, by omega⟩, fun _ h => by have := congrArg Fin.val h; dsimp [p2] at this; omega⟩
                have hmap : (ssetJoin P (stdSimplex 0)).map d2 (.mid 2 0 rfl σ₁ (monoId 0)) =
                    (joinMapHom B.incl (ssetId (stdSimplex 0))).onSimplex 2 (.mid 1 0 rfl ⟨p2, hp2B⟩ (monoId 0)) := by
                  dsimp only [ssetJoin, joinMap, joinMapHom, ssetId, SSetSub.incl]
                  have hcut : cutCount d2 2 = 2 := rfl
                  rw [dif_neg (by omega), dif_neg (by omega)]
                  dsimp only [P, ssetProd, rightCone, ssetJoin, joinMap, stdSimplex, monoComp, σ₁, p2]
                  congr 1
                  · apply Prod.ext
                    · exact monoMap_ext (fun t => match t with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
                    · rw [dif_neg (by change 1 ≠ 0; omega), dif_neg (by change 1 ≠ 2; omega)]; exact rightCone_mid_eq
                  · exact ptSSet_eq _ _
                rw [hmap, hB0 2 (.mid 1 0 rfl ⟨p2, hp2B⟩ (monoId 0))] at hn; exact hn.symm
              have hf1 : (w.1.onSimplex 3 (.mid 2 0 rfl σ₁ (monoId 0))).val ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ = false := by
                have hn := congrArg (fun s : K2Simplex 2 => s.val ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩) (w.1.natural d1 (.mid 2 0 rfl σ₁ (monoId 0)))
                have hmap : (ssetJoin P (stdSimplex 0)).map d1 (.mid 2 0 rfl σ₁ (monoId 0)) = .mid 1 0 rfl e_diag (monoId 0) := by
                  dsimp only [ssetJoin, joinMap]
                  have hcut : cutCount d1 2 = 2 := rfl
                  rw [dif_neg (by omega), dif_neg (by omega)]
                  dsimp only [P, ssetProd, rightCone, ssetJoin, joinMap, stdSimplex, monoComp, σ₁, e_diag]
                  congr 1
                  · apply Prod.ext
                    · exact monoMap_ext (fun t => match t with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
                    · rw [dif_neg (by change 1 ≠ 0; omega), dif_neg (by change 1 ≠ 2; omega)]; exact rightCone_mid_eq
                  · exact ptSSet_eq _ _
                rw [hmap] at hn; exact hn.symm.trans he_diag
              have hf0 : (w.1.onSimplex 3 (.mid 2 0 rfl σ₁ (monoId 0))).val ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ =
                  (w.1.onSimplex 2 (.mid 1 0 rfl (monoId 1, .inr { toFun := fun _ => ⟨0, by omega⟩, monotone := fun _ => Nat.le_refl 0 }) (monoId 0))).val
                    ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ := by
                have hn := congrArg (fun s : K2Simplex 2 => s.val ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩) (w.1.natural d0 (.mid 2 0 rfl σ₁ (monoId 0)))
                have hmap : (ssetJoin P (stdSimplex 0)).map d0 (.mid 2 0 rfl σ₁ (monoId 0)) =
                    .mid 1 0 rfl (monoId 1, .inr { toFun := fun _ => ⟨0, by omega⟩, monotone := fun _ => Nat.le_refl 0 }) (monoId 0) := by
                  dsimp only [ssetJoin, joinMap]
                  have hcut : cutCount d0 2 = 2 := rfl
                  rw [dif_neg (by omega), dif_neg (by omega)]
                  dsimp only [P, ssetProd, rightCone, ssetJoin, joinMap, stdSimplex, monoComp, σ₁]
                  congr 1
                  · apply Prod.ext
                    · exact monoMap_ext (fun t => match t with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
                    · rfl
                  · exact ptSSet_eq _ _
                rw [hmap] at hn; exact hn.symm
              rw [hf0, hf1, hf2, hf3] at hcc
              cases hv : (w.1.onSimplex 2 (.mid 1 0 rfl (monoId 1, .inr { toFun := fun _ => ⟨0, by omega⟩, monotone := fun _ => Nat.le_refl 0 }) (monoId 0))).val
                ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
              · rfl
              · rw [hv] at hcc; cases hcc
        · -- `j = 1, i = 0`: `p : P.simplex 0` is in `B` (every 0-simplex of `P` is in `∂Δ^1 × Y^▷ ⊂ B`)!
          have hj_le : j ≤ 1 := by omega
          have hi0 : i = 0 := by omega
          have hj1 : j = 1 := by omega
          subst hi0; subst hj1
          have hpB : B.mem p := Or.inr (by
            by_cases h0 : (p.1.toFun ⟨0, by omega⟩).val = 0
            · exact ⟨⟨1, by omega⟩, fun t ht => by
                have ht0 : t = ⟨0, by omega⟩ := Fin.ext (by have := t.isLt; dsimp; omega); rw [ht0] at ht
                have h1 := congrArg Fin.val ht; have h2 : (0 : Nat) = 1 := h0.symm.trans h1; omega⟩
            · exact ⟨⟨0, by omega⟩, fun t ht => by
                have ht0 : t = ⟨0, by omega⟩ := Fin.ext (by have := t.isLt; dsimp; omega); rw [ht0] at ht
                have := congrArg Fin.val ht; dsimp at this; exact h0 this⟩)
          have h1 := hB0 2 (.mid 0 1 rfl ⟨p, hpB⟩ d)
          dsimp only [joinMapHom, ssetId, SSetSub.incl] at h1
          rw [h1]; rfl
    · exact (w.1.onSimplex k x).deg a b c hlt
  -- Step 2: For ANY `z : (sliceSSet (ssetComp A.incl h)).simplex 0`, we can flip its value on the two edges
  -- `((0,∞), (1,∞))` and `((0,y), (1,∞))` to get `flipZ z ≠ z` with `θ'.onSimplex 0 (flipZ z) = θ'.onSimplex 0 z`!
  -- Define the 2-cocycle `δ : SSetHom (ssetJoin A.toSSet (stdSimplex 0)) k2SSet` that is `true` on `(u, v, ∞')`
  -- iff `(u.1.val = 0) ∧ (v.1.val = 1)` (i.e., `u` is over `0 ∈ Δ^1` and `v` is over `1 ∈ Δ^1`)!
  -- Wait: `δ(a, b, c) := (a ∈ A over 0) ∧ (b ∈ A over 1) ∧ (c ∈ Δ^0)`!
  -- CHECK COCYCLE CONDITION ON `δ` for ANY 4-tuple `a ≤ b ≤ c ≤ d` in `A * Δ^0`:
  --   Since `A` is ordered by `0 ≤ 1` on `Δ^1` and `A < Δ^0`:
  --   - If `d ∈ A`: all 4 are in `A`, so all 4 triples have `δ = false`.
  --   - If `c ∈ Δ^0`: then `c, d ∈ Δ^0`, so `(a,b,c)` and `(a,b,d)` have the SAME `δ`, and `(a,c,d)`, `(b,c,d)` are `false` -> `xor = false`!
  --   - If `a, b, c ∈ A` and `d ∈ Δ^0`: `(a,b,c)` is `false`. For `(a,b,d), (a,c,d), (b,c,d)`:
  --     The values `(a.1, b.1, c.1) ∈ {0, 1}^3` are monotone (`000`, `001`, `011`, `111`).
  --     - `000`: `false, false, false` -> `xor = false`!
  --     - `001`: `false, true, true` -> `xor = false`!
  --     - `011`: `true, true, false` -> `xor = false`!
  --     - `111`: `false, false, false` -> `xor = false`!
  --   AND `δ` vanishes on `(A ∩ B) * Δ^0` because EVERY simplex of `A ∩ B` lies over `{0}` or `{1}` (never both `0` and `1`:
  --   if a 1-simplex of `A` lies in `Δ^1 × Y`, then both vertices are in `Y`, so by `A.mem` both lie over `0`!
  --   If it lies in `∂Δ^1 × Y^▷`, then both vertices lie over `0` or both lie over `1`!)
  -- OH!! `δ` IS A 10-LINE EXPLICIT 2-COCYCLE ON `A * Δ^0` THAT VANISHES ON `(A ∩ B) * Δ^0` AND IS `true` ON `((0,∞), (1,∞), ∞')`!!
  let isOver0 (x : (ssetJoin A.toSSet (stdSimplex 0)).simplex 0) : Bool :=
    match x with
    | .inl p => decide ((p.1.1.toFun ⟨0, by omega⟩).val = 0)
    | .inr _ => false
  let isOver1 (x : (ssetJoin A.toSSet (stdSimplex 0)).simplex 0) : Bool :=
    match x with
    | .inl p => decide ((p.1.1.toFun ⟨0, by omega⟩).val = 1)
    | .inr _ => false
  let isInR (x : (ssetJoin A.toSSet (stdSimplex 0)).simplex 0) : Bool :=
    match x with
    | .inl _ => false
    | .inr _ => true
  let vtx {k : Nat} (x : (ssetJoin A.toSSet (stdSimplex 0)).simplex k) (t : Fin (k + 1)) :
      (ssetJoin A.toSSet (stdSimplex 0)).simplex 0 :=
    (ssetJoin A.toSSet (stdSimplex 0)).map { toFun := fun _ => t, monotone := fun _ => Nat.le_refl _ } x
  let δVal {k : Nat} (x : (ssetJoin A.toSSet (stdSimplex 0)).simplex k) (a b c : Fin (k + 1)) : Bool :=
    isOver0 (vtx x a) && isOver1 (vtx x b) && isInR (vtx x c)
  -- Vertex type classification: `0` for over 0, `1` for over 1, `2` for inR; monotone along `x`!
  let vtxCls (v : (ssetJoin A.toSSet (stdSimplex 0)).simplex 0) : Nat :=
    match v with
    | .inl p => (p.1.1.toFun ⟨0, by omega⟩).val
    | .inr _ => 2
  have hvtxCls_mono : ∀ {k : Nat} (x : (ssetJoin A.toSSet (stdSimplex 0)).simplex k)
      {a b : Fin (k + 1)}, a.val ≤ b.val → vtxCls (vtx x a) ≤ vtxCls (vtx x b) := by
    intro k x a b hab
    cases x with
    | inl p =>
      dsimp only [vtx, vtxCls, ssetJoin, joinMap, SSetSub.toSSet, ssetProd, stdSimplex, monoComp]
      exact p.1.1.monotone hab
    | inr d => exact Nat.le_refl 2
    | mid i j hij p d =>
      dsimp only [vtx, ssetJoin, joinMap]
      have hcut_pos : ∀ (t : Fin (k + 1)), t.val ≤ i →
          cutCount ({ toFun := fun _ => t, monotone := fun _ => Nat.le_refl _ } : MonoMap 0 k) i = 1 := fun t ht => by
        dsimp [cutCount, cutCountGo]; rw [if_pos ht]
      have hcut_neg : ∀ (t : Fin (k + 1)), ¬ t.val ≤ i →
          cutCount ({ toFun := fun _ => t, monotone := fun _ => Nat.le_refl _ } : MonoMap 0 k) i = 0 := fun t ht => by
        dsimp [cutCount, cutCountGo]; rw [if_neg ht]
      by_cases ha : a.val ≤ i <;> by_cases hb : b.val ≤ i
      · have ha1 := hcut_pos a ha; have hb1 := hcut_pos b hb
        rw [dif_neg (by omega), dif_pos ha1, dif_neg (by omega), dif_pos hb1]
        dsimp only [vtxCls, SSetSub.toSSet, ssetProd, stdSimplex, monoComp]
        exact p.1.1.monotone hab
      · have ha1 := hcut_pos a ha; have hb0 := hcut_neg b hb
        rw [dif_neg (by omega), dif_pos ha1, dif_pos hb0]
        dsimp only [vtxCls]; have := (p.1.1.toFun ⟨a.val, by omega⟩).isLt; omega
      · omega
      · have ha0 := hcut_neg a ha; have hb0 := hcut_neg b hb
        rw [dif_pos ha0, dif_pos hb0]; exact Nat.le_refl 2
  have hδVal_eq : ∀ {k : Nat} (x : (ssetJoin A.toSSet (stdSimplex 0)).simplex k) (a b c : Fin (k + 1)),
      δVal x a b c = (decide (vtxCls (vtx x a) = 0) && decide (vtxCls (vtx x b) = 1) && decide (vtxCls (vtx x c) = 2)) := by
    intro k x a b c
    dsimp only [δVal, isOver0, isOver1, isInR, vtxCls]
    cases vtx x a with
    | mid _ _ h _ _ => omega
    | inr _ => simp
    | inl pa =>
      cases vtx x b with
      | mid _ _ h _ _ => omega
      | inr _ => simp
      | inl pb =>
        cases vtx x c with
        | mid _ _ h _ _ => omega
        | inr _ => simp
        | inl pc =>
          have hlt := (pc.1.1.toFun ⟨0, by omega⟩).isLt
          have hne : (pc.1.1.toFun ⟨0, by omega⟩).val ≠ 2 := by omega
          dsimp only; rw [decide_eq_false hne, Bool.and_false]
  have hδ_cocycle : ∀ {k : Nat} (x : (ssetJoin A.toSSet (stdSimplex 0)).simplex k)
      (a b c d : Fin (k + 1)), a.val ≤ b.val → b.val ≤ c.val → c.val ≤ d.val →
      xor (xor (δVal x b c d) (δVal x a c d)) (xor (δVal x a b d) (δVal x a b c)) = false := by
    intro k x a b c d hab hbc hcd
    rw [hδVal_eq, hδVal_eq, hδVal_eq, hδVal_eq]
    have h1 := hvtxCls_mono x hab
    have h2 := hvtxCls_mono x hbc
    have h3 := hvtxCls_mono x hcd
    have h4 : vtxCls (vtx x d) ≤ 2 := by
      cases vtx x d with
      | inl p => exact Nat.le_of_lt (p.1.1.toFun ⟨0, by omega⟩).isLt
      | inr _ => exact Nat.le_refl 2
      | mid _ _ h _ _ => omega
    have hdec : ∀ x0 x1 x2 x3 : Nat, x0 ≤ x1 → x1 ≤ x2 → x2 ≤ x3 → x3 ≤ 2 →
        xor (xor (decide (x1 = 0) && decide (x2 = 1) && decide (x3 = 2))
                 (decide (x0 = 0) && decide (x2 = 1) && decide (x3 = 2)))
            (xor (decide (x0 = 0) && decide (x1 = 1) && decide (x3 = 2))
                 (decide (x0 = 0) && decide (x1 = 1) && decide (x2 = 2))) = false := by
      intro x0 x1 x2 x3 h01 h12 h23 h32
      have : x0 = 0 ∨ x0 = 1 ∨ x0 = 2 := by omega
      have : x1 = 0 ∨ x1 = 1 ∨ x1 = 2 := by omega
      have : x2 = 0 ∨ x2 = 1 ∨ x2 = 2 := by omega
      have : x3 = 0 ∨ x3 = 1 ∨ x3 = 2 := by omega
      rcases ‹x0 = 0 ∨ x0 = 1 ∨ x0 = 2› with rfl | rfl | rfl <;>
      rcases ‹x1 = 0 ∨ x1 = 1 ∨ x1 = 2› with rfl | rfl | rfl <;>
      rcases ‹x2 = 0 ∨ x2 = 1 ∨ x2 = 2› with rfl | rfl | rfl <;>
      rcases ‹x3 = 0 ∨ x3 = 1 ∨ x3 = 2› with rfl | rfl | rfl <;> first | rfl | omega
    exact hdec _ _ _ _ h1 h2 h3 h4
  -- Now flip any `z : (sliceSSet (ssetComp A.incl h)).simplex 0` by XORing with `δVal`!
  let flipZ (z : (sliceSSet (ssetComp A.incl h)).simplex 0) : (sliceSSet (ssetComp A.incl h)).simplex 0 :=
    ⟨{
      onSimplex := fun k x => {
        val := fun a b c => xor ((z.1.onSimplex k x).val a b c) (δVal x a b c)
        deg := fun a b c hdeg => by
          rw [(z.1.onSimplex k x).deg a b c hdeg, hδVal_eq]
          have hfalse : (decide (vtxCls (vtx x a) = 0) && decide (vtxCls (vtx x b) = 1) && decide (vtxCls (vtx x c) = 2)) = false := by
            by_cases hab : a.val < b.val
            · have hcb : c.val ≤ b.val := Nat.le_of_not_lt (fun hbc => hdeg ⟨hab, hbc⟩)
              have hmono := hvtxCls_mono x hcb
              by_cases h1 : vtxCls (vtx x b) = 1 <;> by_cases h2 : vtxCls (vtx x c) = 2 <;> simp [h1, h2] <;> omega
            · have hba : b.val ≤ a.val := Nat.le_of_not_lt hab
              have hmono := hvtxCls_mono x hba
              by_cases h0 : vtxCls (vtx x a) = 0 <;> by_cases h1 : vtxCls (vtx x b) = 1 <;> simp [h0, h1] <;> omega
          rw [hfalse]; rfl
        cocycle := fun a b c d hab hbc hcd => by
          have hz := (z.1.onSimplex k x).cocycle a b c d hab hbc hcd
          have hd := hδ_cocycle x a b c d hab hbc hcd
          have hxor4 : ∀ a1 a2 a3 a4 b1 b2 b3 b4 : Bool,
              xor (xor a1 a2) (xor a3 a4) = false →
              xor (xor b1 b2) (xor b3 b4) = false →
              xor (xor (xor a1 b1) (xor a2 b2)) (xor (xor a3 b3) (xor a4 b4)) = false := by decide
          exact hxor4 _ _ _ _ _ _ _ _ hz hd
      }
      natural := fun {m k} φ x => by
        apply k2Simplex_ext; intro a b c
        have hnat := congrArg (fun s : K2Simplex m => s.val a b c) (z.1.natural φ x)
        dsimp only [k2SSet] at hnat ⊢
        rw [hnat]
        congr 1
        have hvtx_nat : ∀ t : Fin (m + 1), vtx ((ssetJoin A.toSSet (stdSimplex 0)).map φ x) t = vtx x (φ.toFun t) := fun t => by
          dsimp only [vtx]
          rw [← (ssetJoin A.toSSet (stdSimplex 0)).map_comp]
          rfl
        dsimp only [δVal]
        rw [hvtx_nat a, hvtx_nat b, hvtx_nat c]
    }, by
      apply ssetHom_ext; intro k p
      apply k2Simplex_ext; intro a b c
      have h1 := congrArg (fun φ' : SSetHom A.toSSet k2SSet => (φ'.onSimplex k p).val a b c) z.2
      dsimp only [ssetComp, joinInl] at h1 ⊢
      rw [h1]
      -- `vtx (.inl p) c` is `.inl _`, so `isInR = false`!
      have hR : isInR (vtx (.inl p) c) = false := rfl
      dsimp only [δVal]; rw [hR, Bool.and_false, Bool.xor_false]⟩
  have hflip_ne : ∀ z, flipZ z ≠ z := by
    intro z heq
    -- Evaluate at `x = .mid 1 0 rfl ⟨(monoId 1, .inr _), _⟩ (monoId 0)`!
    let pA : A.toSSet.simplex 1 := ⟨(monoId 1, .inr { toFun := fun _ => ⟨0, by omega⟩, monotone := fun _ => Nat.le_refl 0 }),
      fun t ⟨y, hy⟩ => by dsimp [rightCone, ssetJoin, joinMap] at hy; cases hy⟩
    let x0 : (ssetJoin A.toSSet (stdSimplex 0)).simplex 2 := .mid 1 0 rfl pA (monoId 0)
    have hv := congrArg (fun w : (sliceSSet (ssetComp A.incl h)).simplex 0 =>
      (w.1.onSimplex 2 x0).val ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩) heq
    dsimp only [flipZ] at hv
    have hδ1 : δVal x0 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ = true := by
      dsimp only [δVal, isOver0, isOver1, isInR, vtx, x0, pA, ssetJoin, joinMap]
      rw [dif_neg (by change 1 ≠ 0; omega), dif_pos (by rfl), dif_neg (by change 1 ≠ 0; omega), dif_pos (by rfl), dif_pos (by rfl)]
      rfl
    rw [hδ1] at hv
    cases hz0 : (z.1.onSimplex 2 x0).val ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ <;> (rw [hz0] at hv; cases hv)
  have hflip_θ' : ∀ z, θ'.onSimplex 0 (flipZ z) = θ'.onSimplex 0 z := by
    intro z
    apply Subtype.ext; apply Prod.ext
    · apply Subtype.ext; apply ssetHom_ext; intro k x
      apply k2Simplex_ext; intro a b c
      dsimp only [θ', sliceRelMap, slicePre, ssetComp, flipZ]
      -- Show `δVal (joinMapHom (A.restrict B).incl id x) a b c = false`!
      suffices h0 : δVal ((joinMapHom (A.restrict B).incl (ssetId (stdSimplex 0))).onSimplex k x) a b c = false by
        rw [h0, Bool.xor_false]
      -- If `isOver0` at `a` and `isOver1` at `b`, then `x` has a simplex in `A ∩ B` hitting both `0` and `1`!
      cases x with
      | inl _ => dsimp [δVal, isInR, vtx, joinMapHom, ssetJoin, joinMap]; rw [Bool.and_false]
      | inr _ => rfl
      | mid i j hij p d =>
        -- `p.1.1 : P.simplex i`, `p.1.2 : A.mem p.1.1`, `p.2 : B.mem p.1.1`
        -- Since `p.2 : B.mem p.1.1`, either `p.1.1.2 = .inl y` (then by `A.mem`, EVERY vertex of `p.1.1` lies over `0`, so `isOver1 = false`!)
        -- or `p.1.1.1` misses `0` or `1` (so cannot have both `isOver0` and `isOver1`!)
        rcases p.2 with ⟨y, hy⟩ | ⟨m, hm⟩
        · have hb0 : isOver1 (vtx ((joinMapHom (A.restrict B).incl (ssetId (stdSimplex 0))).onSimplex k (.mid i j hij p d)) b) = false := by
            dsimp only [vtx, joinMapHom, ssetId, SSetSub.incl, ssetJoin, joinMap]
            by_cases hb : b.val ≤ i
            · have hb1 : cutCount ({ toFun := fun _ => b, monotone := fun _ => Nat.le_refl _ } : MonoMap 0 k) i = 1 := by
                dsimp [cutCount, cutCountGo]; rw [if_pos hb]
              rw [dif_neg (by omega), dif_pos hb1]
              dsimp only [isOver1]
              have h0 := p.1.2 ⟨b.val, by omega⟩ ⟨ptSSet.map _ y, by
                dsimp only [rightCone, ssetJoin]; rw [hy]; rfl⟩
              dsimp only [SSetSub.toSSet, ssetProd, stdSimplex, monoComp]
              have h0' : (p.1.1.1.toFun ⟨b.val, by omega⟩).val = 0 := h0
              have hne : (p.1.1.1.toFun ⟨b.val, by omega⟩).val ≠ 1 := by omega
              exact decide_eq_false hne
            · have hb0' : cutCount ({ toFun := fun _ => b, monotone := fun _ => Nat.le_refl _ } : MonoMap 0 k) i = 0 := by
                dsimp [cutCount, cutCountGo]; rw [if_neg hb]
              rw [dif_pos hb0']
          dsimp only [δVal]; rw [hb0, Bool.and_false, Bool.false_and]
        · have hm01 : m.val = 0 ∨ m.val = 1 := by omega
          rcases hm01 with hm0 | hm1
          · have ha0 : isOver0 (vtx ((joinMapHom (A.restrict B).incl (ssetId (stdSimplex 0))).onSimplex k (.mid i j hij p d)) a) = false := by
              dsimp only [vtx, joinMapHom, ssetId, SSetSub.incl, ssetJoin, joinMap]
              by_cases ha : a.val ≤ i
              · have ha1 : cutCount ({ toFun := fun _ => a, monotone := fun _ => Nat.le_refl _ } : MonoMap 0 k) i = 1 := by
                  dsimp [cutCount, cutCountGo]; rw [if_pos ha]
                rw [dif_neg (by omega), dif_pos ha1]
                dsimp only [isOver0]
                have hne : (p.1.1.1.toFun ⟨a.val, by omega⟩).val ≠ 0 := fun h => hm ⟨a.val, by omega⟩ (Fin.ext (by dsimp; omega))
                dsimp only [SSetSub.toSSet, ssetProd, stdSimplex, monoComp]
                simp [hne]
              · have ha0' : cutCount ({ toFun := fun _ => a, monotone := fun _ => Nat.le_refl _ } : MonoMap 0 k) i = 0 := by
                  dsimp [cutCount, cutCountGo]; rw [if_neg ha]
                rw [dif_pos ha0']
            dsimp only [δVal]; rw [ha0, Bool.false_and, Bool.false_and]
          · have hb0 : isOver1 (vtx ((joinMapHom (A.restrict B).incl (ssetId (stdSimplex 0))).onSimplex k (.mid i j hij p d)) b) = false := by
              dsimp only [vtx, joinMapHom, ssetId, SSetSub.incl, ssetJoin, joinMap]
              by_cases hb : b.val ≤ i
              · have hb1 : cutCount ({ toFun := fun _ => b, monotone := fun _ => Nat.le_refl _ } : MonoMap 0 k) i = 1 := by
                  dsimp [cutCount, cutCountGo]; rw [if_pos hb]
                rw [dif_neg (by omega), dif_pos hb1]
                dsimp only [isOver1]
                have hne : (p.1.1.1.toFun ⟨b.val, by omega⟩).val ≠ 1 := fun h => hm ⟨b.val, by omega⟩ (Fin.ext (by dsimp; omega))
                dsimp only [SSetSub.toSSet, ssetProd, stdSimplex, monoComp]
                simp [hne]
              · have hb0' : cutCount ({ toFun := fun _ => b, monotone := fun _ => Nat.le_refl _ } : MonoMap 0 k) i = 0 := by
                  dsimp [cutCount, cutCountGo]; rw [if_neg hb]
                rw [dif_pos hb0']
            dsimp only [δVal]; rw [hb0, Bool.and_false, Bool.false_and]
    · apply Subtype.ext; apply ssetHom_ext; intro _ _; exact ptSSet_eq _ _
  -- Step 3: Derive contradiction from `hpb : IsPullbackSquare θ θ' u v`!
  -- `θ'(u(α₀)) = v(θ(α₀)) = v(y₀)`, and `θ'(flipZ (u(α₀))) = θ'(u(α₀)) = v(y₀)`!
  have hcomm : v.onSimplex 0 y₀ = θ'.onSimplex 0 (u.onSimplex 0 α₀) :=
    congrArg (fun φ => SSetHom.onSimplex φ 0 α₀) hpb.1
  -- `hcomm : v.onSimplex 0 y₀ = θ'.onSimplex 0 (u.onSimplex 0 α₀)`
  have hsurj := (hpb.2 0).2 y₀ (flipZ (u.onSimplex 0 α₀)) (hcomm.trans (hflip_θ' (u.onSimplex 0 α₀)).symm)
  obtain ⟨w, hwθ, hwu⟩ := hsurj
  have hw_eq : w = α₀ := hθ_inj w hwθ
  rw [hw_eq] at hwu
  exact hflip_ne (u.onSimplex 0 α₀) hwu.symm

/-! ### Part 3: Exact Pushout Criterion (Converse) -/

private theorem part3 (P X S : SSet) (A B : SSetSub P) (q : SSetHom X S) (h : SSetHom P X)
    (hcov : ∀ (k : Nat) (x : P.simplex k), A.mem x ∨ B.mem x) :
    IsPullbackSquare
      (sliceRelMap B q h)
      (sliceRelMap (A.restrict B) q (ssetComp A.incl h))
      (slicePre A.incl h)
      (sliceRelBaseMap A B q h) := by
  refine ⟨?_, ?_⟩
  · apply ssetHom_ext; intro k α
    apply Subtype.ext; apply Prod.ext
    · apply Subtype.ext; apply ssetHom_ext; intro n x
      cases x <;> rfl
    · apply Subtype.ext; apply ssetHom_ext; intro n x
      cases x <;> rfl
  · intro k
    constructor
    · -- Injectivity
      intro w₁ w₂ hθ hA
      apply Subtype.ext; apply ssetHom_ext; intro n x
      cases x with
      | inl p =>
        have h1 := congrArg (fun φ : SSetHom P X => φ.onSimplex n p) w₁.2
        have h2 := congrArg (fun φ : SSetHom P X => φ.onSimplex n p) w₂.2
        exact h1.trans h2.symm
      | inr d =>
        exact congrArg (fun p => p.1.1.1.onSimplex n (.inr d)) hθ
      | mid i j hij p d =>
        rcases hcov i p with hpA | hpB
        · exact congrArg (fun α => α.1.onSimplex n (.mid i j hij ⟨p, hpA⟩ d)) hA
        · exact congrArg (fun q' => q'.1.1.1.onSimplex n (.mid i j hij ⟨p, hpB⟩ d)) hθ
    · -- Surjectivity
      intro y z hyz
      have hAB : ∀ (n : Nat) (x : (ssetJoin (A.restrict B).toSSet (stdSimplex k)).simplex n),
          y.1.1.1.onSimplex n ((joinMapHom (A.restrictToRight B) (ssetId (stdSimplex k))).onSimplex n x) =
          z.1.onSimplex n ((joinMapHom (A.restrict B).incl (ssetId (stdSimplex k))).onSimplex n x) :=
        fun n x => congrArg (fun p => p.1.1.1.onSimplex n x) hyz
      let onS : ∀ n : Nat, (ssetJoin P (stdSimplex k)).simplex n → X.simplex n := fun n x =>
        match x with
        | .inl p => h.onSimplex n p
        | .inr d => y.1.1.1.onSimplex n (.inr d)
        | .mid i j hij p d =>
          @dite _ (A.mem p) (Classical.propDecidable _)
            (fun hpA => z.1.onSimplex n (.mid i j hij ⟨p, hpA⟩ d))
            (fun hpA => y.1.1.1.onSimplex n (.mid i j hij ⟨p, (hcov i p).resolve_left hpA⟩ d))
      have honS_A : ∀ (n : Nat) (x : (ssetJoin A.toSSet (stdSimplex k)).simplex n),
          onS n ((joinMapHom A.incl (ssetId (stdSimplex k))).onSimplex n x) = z.1.onSimplex n x := by
        intro n x
        cases x with
        | inl p =>
          have h1 := congrArg (fun φ : SSetHom A.toSSet X => φ.onSimplex n p) z.2
          exact h1.symm
        | inr d =>
          exact hAB n (.inr d)
        | mid i j hij p d =>
          dsimp only [onS, joinMapHom, ssetId, SSetSub.incl]
          rw [dif_pos p.2]; rfl
      have honS_B : ∀ (n : Nat) (x : (ssetJoin B.toSSet (stdSimplex k)).simplex n),
          onS n ((joinMapHom B.incl (ssetId (stdSimplex k))).onSimplex n x) = y.1.1.1.onSimplex n x := by
        intro n x
        cases x with
        | inl p =>
          have h1 := congrArg (fun φ : SSetHom B.toSSet X => φ.onSimplex n p) y.1.1.2
          exact h1.symm
        | inr d => rfl
        | mid i j hij p d =>
          dsimp only [onS, joinMapHom, ssetId, SSetSub.incl]
          by_cases hpA : A.mem p.1
          · rw [dif_pos hpA]
            exact (hAB n (.mid i j hij ⟨⟨p.1, hpA⟩, p.2⟩ d)).symm
          · rw [dif_neg hpA]; rfl
      let α : (sliceSSet h).simplex k := ⟨{
        onSimplex := onS
        natural := fun {m n} φ x => by
          cases x with
          | inl p => exact h.natural φ p
          | inr d => exact y.1.1.1.natural φ (.inr d)
          | mid i j hij p d =>
            rcases hcov i p with hpA | hpB
            · have h1 := honS_A n (.mid i j hij ⟨p, hpA⟩ d)
              have h2 := honS_A m ((ssetJoin A.toSSet (stdSimplex k)).map φ (.mid i j hij ⟨p, hpA⟩ d))
              rw [(joinMapHom A.incl (ssetId (stdSimplex k))).natural φ (.mid i j hij ⟨p, hpA⟩ d)] at h2
              dsimp only [joinMapHom, ssetId, SSetSub.incl] at h1 h2
              rw [h2, z.1.natural φ (.mid i j hij ⟨p, hpA⟩ d), ← h1]
            · have h1 := honS_B n (.mid i j hij ⟨p, hpB⟩ d)
              have h2 := honS_B m ((ssetJoin B.toSSet (stdSimplex k)).map φ (.mid i j hij ⟨p, hpB⟩ d))
              rw [(joinMapHom B.incl (ssetId (stdSimplex k))).natural φ (.mid i j hij ⟨p, hpB⟩ d)] at h2
              dsimp only [joinMapHom, ssetId, SSetSub.incl] at h1 h2
              rw [h2, y.1.1.1.natural φ (.mid i j hij ⟨p, hpB⟩ d), ← h1]
      }, by apply ssetHom_ext; intro _ _; rfl⟩
      refine ⟨α, ?_, ?_⟩
      · apply Subtype.ext; apply Prod.ext
        · apply Subtype.ext; apply ssetHom_ext; intro n x; exact honS_B n x
        · apply Subtype.ext; apply ssetHom_ext; intro n x
          cases x with
          | inl p =>
            have h1 := congrArg (fun φ : SSetHom P S => φ.onSimplex n p) y.1.2.2
            exact h1.symm
          | inr d =>
            have h1 := congrArg (fun α' => α'.1.onSimplex n (.inr d)) y.2
            exact h1
          | mid i j hij p d =>
            rcases hcov i p with hpA | hpB
            · have h1 := honS_A n (.mid i j hij ⟨p, hpA⟩ d)
              have h2 := congrArg (fun p' => p'.1.2.1.onSimplex n (.mid i j hij ⟨p, hpA⟩ d)) hyz
              dsimp only [slicePost, sliceRelMap, slicePre, sliceRelBaseMap, joinMapHom, ssetId, SSetSub.incl, ssetComp, α] at h1 h2 ⊢
              rw [h1]; exact h2.symm
            · have h1 := honS_B n (.mid i j hij ⟨p, hpB⟩ d)
              have h2 := congrArg (fun α' => α'.1.onSimplex n (.mid i j hij ⟨p, hpB⟩ d)) y.2
              dsimp only [slicePost, sliceRelMap, slicePre, joinMapHom, ssetId, SSetSub.incl, ssetComp, α] at h1 h2 ⊢
              rw [h1]; exact h2
      · apply Subtype.ext; apply ssetHom_ext; intro n x; exact honS_A n x

end OMA_mo_441030_Proof

theorem OMA.solution : type_of% @OMA.S_mo_441030.main :=
  ⟨OMA_mo_441030_Proof.part1,
   OMA_mo_441030_Proof.part2,
   OMA_mo_441030_Proof.part3⟩
