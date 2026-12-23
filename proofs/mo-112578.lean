import OMAStatements.S_mo_112578

theorem OMA.solution : type_of% @OMA.S_mo_112578.main := by
  intro W S D X P L _ _ _ _ a u v V i j χ cls add z U dbl twice br rel deg
    hinj hsum hUz hdz hUadd hdadd hUd hUbr hbr1 hbr2 hclsu hclsv hV hχ hext hpush hrel hdeg
  have hfold : ∀ (f : P → P), f z = z → (∀ x y, f (add x y) = add (f x) (f y)) →
      ∀ l : List (L × L), f (l.foldr (fun b t => add (br b.1 b.2) t) z) =
        l.foldr (fun b t => add (f (br b.1 b.2)) t) z := by
    intro f hf0 hfadd l
    induction l with
    | nil => exact hf0
    | cons b l ih => simp only [List.foldr]; rw [hfadd, ih]
  have hkey : ∀ x, U x = dbl (dbl x) := by
    intro x
    apply hinj
    obtain ⟨l, hl⟩ := hsum x
    rw [← hUd, hl, hfold U hUz hUadd]
    have h2 := hfold (fun y => dbl (dbl y)) (by simp only [hdz])
      (fun x y => by simp only [hdadd]) l
    rw [h2]
    simp only [hUbr, hbr1, hbr2]
  have hcls : cls (a.comp v) = cls (u.comp a) := by rw [hclsv, hclsu, hkey]
  obtain ⟨e, he, hre⟩ := hext (χ.comp V) (a.comp v) (u.comp a)
    (fun s => by simp [hV, hχ]) hcls
  obtain ⟨F, hFj, hFχ⟩ := hpush (j.comp u) e (fun s => by simpa using he s)
  refine ⟨F, ?_, fun w => by simpa using hFj w⟩
  rw [hdeg F (fun w => ⟨u w, by simpa using hFj w⟩)]
  have : F.comp χ = e := by ext t; simpa using hFχ t
  rw [this, hre, hrel]
