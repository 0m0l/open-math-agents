import OMAStatements.S_mo_208461
open OMA.S_mo_208461

theorem OMA.solution : type_of% @OMA.S_mo_208461.main := by
  intro n G hn H
  obtain rfl | h4 : n = 3 ∨ 4 ≤ n := by omega
  · left; refine ⟨rfl, ?_⟩
    have A {u v : Fin 3} (h : u ≠ v) : G.Adj u v := H.1 (by unfold Boundary; grind)
    have D {u v : Fin 3} (h : u ≠ v) : graphDistance G u v = 1 :=
      le_antisymm (Nat.sInf_le ⟨.cons (A h) .nil, rfl⟩)
        (le_csInf ⟨_, .cons (A h) .nil, rfl⟩ fun _ ⟨p, hp⟩ => by
          cases p with | nil => cases h rfl | cons _ _ => dsimp at hp; omega)
    have M {u v w : Fin 3} (h : u ≠ v) : graphDistance G w v ≤ graphDistance G u v := by
      rw [D h]; by_cases e : w = v
      · exact e ▸ Nat.le_succ_of_le (Nat.sInf_le ⟨.nil, rfl⟩)
      · rw [D e]
    ext u v; exact ⟨And.left, fun h => ⟨h, fun _ _ => M h, fun _ _ => M h.symm⟩⟩
  · right
    let s (x : Fin n) : Fin n := ⟨if x.val + 1 = n then 0 else x.val + 1, by split <;> omega⟩
    have sv (x : Fin n) : (s x).val = if x.val + 1 = n then 0 else x.val + 1 := rfl
    have B (x : Fin n) : Boundary x (s x) := by
      unfold Boundary; rw [sv]; have := x.isLt; split <;> omega
    have S {u v : Fin n} (e : u ≠ v) (w : G.Walk u v) (h : graphDistance G u v ≤ 1) :
        G.Adj u v := by
      obtain ⟨q, hq⟩ := Nat.sInf_mem (⟨_, w, rfl⟩ : {k | ∃ p : G.Walk u v, p.length = k}.Nonempty)
      have := hq.le.trans h
      cases q with
      | nil => cases e rfl
      | cons a q => cases q with | nil => exact a | cons _ _ => simp at this
    have D {x y : Fin n} (g : G.Adj x y) : graphDistance G x y ≤ 1 :=
      Nat.sInf_le ⟨.cons g .nil, rfl⟩
    have X {w x y z : Fin n} (p : w.val < x.val) (q : x.val < y.val) (r : y.val < z.val)
      (g : G.Adj w y) := H.2 p q r g
    have F (a : Fin n) : (strongResolving G)ᶜ.Adj (s a) (s (s a)) := by
      set u := s a; set v := s u; set b := s v
      have hau := H.1 (B a); have huv := H.1 (B u); have hvb := H.1 (B v)
      have := a.isLt
      have hu := sv a; have hv := sv u; have hb := sv v
      change u.val = _ at hu; change v.val = _ at hv; change b.val = _ at hb
      split_ifs at hu hv hb <;> try omega
      all_goals
        refine ⟨huv.ne, fun h => ?_⟩
        have e := S (Fin.ne_of_val_ne (by omega)) (.cons hau (.cons huv .nil))
          ((h.2.1 a hau.symm).trans (D huv))
        have f := (S (Fin.ne_of_val_ne (by omega)) (.cons hvb.symm (.cons huv.symm .nil))
          ((h.2.2 b hvb).trans (D huv.symm))).symm
      · exact X (by omega) (by omega) (by omega) f e.symm
      · exact X (by omega) (by omega) (by omega) e.symm f.symm
      · exact X (by omega) (by omega) (by omega) f.symm e
      · exact X (by omega) (by omega) (by omega) e f
    have P (x : Fin n) : (strongResolving G)ᶜ.Adj x (s x) := by
      let a : Fin n := ⟨if x.val = 0 then n - 1 else x.val - 1, by split <;> omega⟩
      exact (Fin.ext (by rw [sv]; dsimp [a]; have := x.isLt; split_ifs <;> omega) : s a = x) ▸ F a
    refine ⟨h4, fun u v h => ?_⟩
    have : v = s u ∨ u = s v := by
      unfold Boundary at h
      have := u.isLt; have := v.isLt
      rcases h with h | h | h | h <;> [left; right; right; left] <;>
        exact Fin.ext (by rw [sv]; split_ifs <;> omega)
    exact this.elim (· ▸ P u) (fun e => (e ▸ P v).symm)
