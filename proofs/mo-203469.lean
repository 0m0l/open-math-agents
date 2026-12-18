import OMAStatements.S_mo_203469

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_203469.main := by
  classical
  intro C _ A B D f g _ _ _ hg _ _
  by_contra! lifts
  apply hg
  constructor
  intro Z u v huv
  obtain ⟨P,e,a,he,ha⟩ := lifts Z u
  obtain ⟨Q,d,b,hd,hb⟩ := lifts P (e ≫ v)
  have same : (d ≫ a) ≫ (f ≫ g) = b ≫ (f ≫ g) := by
    calc
      (d ≫ a) ≫ (f ≫ g) = (d ≫ (a ≫ f)) ≫ g := by simp
      _ = d ≫ e ≫ (u ≫ g) := by rw [←ha]; simp
      _ = d ≫ e ≫ (v ≫ g) := by rw [huv]
      _ = (d ≫ (e ≫ v)) ≫ g := by simp
      _ = b ≫ (f ≫ g) := by rw [hb]; simp
  have factor : d ≫ a = b := (cancel_mono (f ≫ g)).mp same
  apply (cancel_epi e).mp
  apply (cancel_epi d).mp
  calc
    d ≫ (e ≫ u) = (d ≫ a) ≫ f := by rw [ha]; simp
    _ = b ≫ f := by rw [factor]
    _ = d ≫ (e ≫ v) := hb.symm
