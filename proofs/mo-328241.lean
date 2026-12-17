import OMAStatements.S_mo_328241
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Fin.Basic

open OMA.S_mo_328241

private lemma coface_val (k : ℕ) (i : Fin (k + 2)) (x : Fin (k + 1)) :
    (coface k i x).val = if x.val < i.val then x.val else x.val + 1 := by
  change (if h : x.val < i.val then (⟨x.val, by omega⟩ : Fin (k + 2))
    else ⟨x.val + 1, by omega⟩).val = _
  split_ifs <;> rfl

private lemma codegen_val (k : ℕ) (j : Fin (k + 1)) (x : Fin (k + 2)) :
    (codegen k j x).val = if x.val ≤ j.val then x.val else x.val - 1 := by
  change (if h : x.val ≤ j.val then (⟨x.val, by omega⟩ : Fin (k + 1))
    else ⟨x.val - 1, by omega⟩).val = _
  split_ifs <;> rfl

private lemma generated_aux :
    ∀ (s m n : ℕ), m + n = s → ∀ (f : Fin (m + 1) →o Fin (n + 1)), Generated f := by
  intro s
  induction s with
  | zero =>
    intro m n hmn f
    have hm : m = 0 := by omega
    have hn : n = 0 := by omega
    subst hm; subst hn
    have hEq : f = OrderHom.id := by
      ext x
      have hx : x.val = 0 := by omega
      have hfx : (f x).val = 0 := by omega
      exact hfx.trans hx.symm
    rw [hEq]
    exact Generated.id 0
  | succ s ih =>
    intro m n hmn f
    by_cases hinj : Function.Injective f
    · by_cases hsurj : Function.Surjective f
      · have hstrict : StrictMono f := f.monotone.strictMono_of_injective hinj
        have hge : ∀ (k : ℕ) (hk : k < m + 1), k ≤ (f ⟨k, hk⟩).val := by
          intro k
          induction k with
          | zero => intro _; omega
          | succ k ihk =>
            intro hk
            have hlt : (f ⟨k, by omega⟩).val < (f ⟨k + 1, hk⟩).val :=
              hstrict (show (⟨k, by omega⟩ : Fin (m + 1)) < ⟨k + 1, hk⟩ by
                simp [Fin.lt_def])
            have hprev := ihk (by omega)
            omega
        have heq_val : ∀ (k : ℕ) (hk : k < m + 1), (f ⟨k, hk⟩).val = k := by
          intro k
          induction k using Nat.strong_induction_on with
          | _ k ihk =>
            intro hk
            have hk_n : k < n + 1 := by
              have h1 := hge k hk
              have h2 := (f ⟨k, hk⟩).isLt
              omega
            obtain ⟨x, hx⟩ := hsurj ⟨k, hk_n⟩
            have hfx_val : (f x).val = k := by simpa using congrArg Fin.val hx
            by_cases hxk : x.val < k
            · have h1 := ihk x.val hxk x.isLt
              have h2 : (f ⟨x.val, x.isLt⟩).val = (f x).val := rfl
              omega
            · by_cases hxk2 : k < x.val
              · have hlt : (f ⟨k, hk⟩).val < (f x).val :=
                  hstrict (show (⟨k, hk⟩ : Fin (m + 1)) < x by simp [Fin.lt_def, hxk2])
                have h1 := hge k hk
                omega
              · have hx_eq : x = ⟨k, hk⟩ := Fin.ext (by omega)
                rw [← hx_eq]
                exact hfx_val
        have hmn_eq : m = n := by
          by_contra hne
          have hle : m ≤ n := by
            have h1 := hge m (by omega)
            have h2 := (f ⟨m, by omega⟩).isLt
            omega
          have hlt : m + 1 < n + 1 := by omega
          obtain ⟨x, hx⟩ := hsurj ⟨m + 1, hlt⟩
          have h1 := heq_val x.val x.isLt
          have h2 : (f x).val = m + 1 := by simpa using congrArg Fin.val hx
          have h3 := x.isLt
          have h4 : (f ⟨x.val, x.isLt⟩).val = (f x).val := rfl
          omega
        subst hmn_eq
        have hEq : f = OrderHom.id := by
          ext x
          exact heq_val x.val x.isLt
        rw [hEq]
        exact Generated.id m
      · have hex : ∃ i : Fin (n + 1), ∀ x : Fin (m + 1), f x ≠ i := by
          by_contra hall
          push Not at hall
          exact hsurj hall
        obtain ⟨i, hi⟩ := hex
        cases n with
        | zero =>
          have h0 : f ⟨0, by omega⟩ = i := Fin.ext (by omega)
          exact False.elim (hi ⟨0, by omega⟩ h0)
        | succ n' =>
          let g : Fin (m + 1) →o Fin (n' + 1) :=
            { toFun := fun x =>
                if h : (f x).val < i.val then ⟨(f x).val, by omega⟩
                else ⟨(f x).val - 1, by
                  have hne : (f x).val ≠ i.val := fun h' => hi x (Fin.ext h')
                  have hlt := (f x).isLt
                  omega⟩
              monotone' := by
                intro x y hxy
                have hfxy : (f x).val ≤ (f y).val := f.monotone hxy
                have hnex : (f x).val ≠ i.val := fun h' => hi x (Fin.ext h')
                have hney : (f y).val ≠ i.val := fun h' => hi y (Fin.ext h')
                change (if h : (f x).val < i.val then (⟨(f x).val, by omega⟩ : Fin (n' + 1))
                    else ⟨(f x).val - 1, by omega⟩).val ≤
                  (if h : (f y).val < i.val then (⟨(f y).val, by omega⟩ : Fin (n' + 1))
                    else ⟨(f y).val - 1, by omega⟩).val
                split_ifs <;> simp <;> omega }
          have hg_val : ∀ x : Fin (m + 1),
              (g x).val = if (f x).val < i.val then (f x).val else (f x).val - 1 := by
            intro x
            change (if h : (f x).val < i.val then (⟨(f x).val, by omega⟩ : Fin (n' + 1))
              else ⟨(f x).val - 1, by omega⟩).val = _
            split_ifs <;> rfl
          have hcomp : f = (coface n' i).comp g := by
            ext x
            have hne : (f x).val ≠ i.val := fun h' => hi x (Fin.ext h')
            change (f x).val = (coface n' i (g x)).val
            rw [coface_val, hg_val]
            split_ifs <;> omega
          rw [hcomp]
          exact Generated.comp (Generated.coface n' i) (ih m n' (by omega) g)
    · have hex : ∃ x y : Fin (m + 1), x.val < y.val ∧ f x = f y := by
        by_contra hall
        push Not at hall
        apply hinj
        intro x y hxy
        by_contra hne
        have hlt : x.val < y.val ∨ y.val < x.val := by
          have : x.val ≠ y.val := fun h => hne (Fin.ext h)
          omega
        rcases hlt with h | h
        · exact hall x y h hxy
        · exact hall y x h hxy.symm
      obtain ⟨x, y, hxy, hfxy⟩ := hex
      cases m with
      | zero => omega
      | succ m' =>
        have hxj : x.val < m' + 1 := by omega
        let j : Fin (m' + 1) := ⟨x.val, hxj⟩
        have hfeq : f ⟨j.val, by omega⟩ = f ⟨j.val + 1, by omega⟩ := by
          have h1 : f ⟨j.val, by omega⟩ ≤ f ⟨j.val + 1, by omega⟩ :=
            f.monotone (show (⟨j.val, by omega⟩ : Fin (m' + 2)) ≤ ⟨j.val + 1, by omega⟩ by
              simp only [Fin.le_def]; omega)
          have h2 : f ⟨j.val + 1, by omega⟩ ≤ f y :=
            f.monotone (show (⟨j.val + 1, by omega⟩ : Fin (m' + 2)) ≤ y by
              simp only [Fin.le_def, j]; omega)
          have h3 : f ⟨j.val, by omega⟩ = f y := by
            have hx_eq : (⟨j.val, by omega⟩ : Fin (m' + 2)) = x := Fin.ext rfl
            rw [hx_eq, hfxy]
          exact le_antisymm h1 (h3 ▸ h2)
        let j1 : Fin (m' + 2) := ⟨j.val + 1, by omega⟩
        let g : Fin (m' + 1) →o Fin (n + 1) := f.comp (coface m' j1)
        have hcomp : f = g.comp (codegen m' j) := by
          ext z
          change (f z).val = (f (coface m' j1 (codegen m' j z))).val
          have harg_val : (coface m' j1 (codegen m' j z)).val =
              if z.val = j.val + 1 then j.val else z.val := by
            rw [coface_val, codegen_val]
            have hj1 : j1.val = j.val + 1 := rfl
            rw [hj1]
            split_ifs <;> omega
          by_cases hz : z.val = j.val + 1
          · have h1 : coface m' j1 (codegen m' j z) = ⟨j.val, by omega⟩ :=
              Fin.ext (by rw [harg_val, if_pos hz])
            have h2 : z = ⟨j.val + 1, by omega⟩ := Fin.ext hz
            rw [h1]
            exact (congrArg (fun t => (f t).val) h2).trans (congrArg Fin.val hfeq.symm)
          · have h1 : coface m' j1 (codegen m' j z) = z :=
              Fin.ext (by rw [harg_val, if_neg hz])
            rw [h1]
        rw [hcomp]
        exact Generated.comp (ih m' n (by omega) g) (Generated.codegen m' j)

theorem OMA.solution : type_of% @OMA.S_mo_328241.main :=
  fun m n f => generated_aux (m + n) m n rfl f
