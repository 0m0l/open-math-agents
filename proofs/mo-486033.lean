import OMAStatements.S_mo_486033
open OMA.S_mo_486033
-- Golfed: merged perturbation boxes, nlinarith with product hints, AddMonoidHom.mk'.
theorem OMA.solution : type_of% @OMA.S_mo_486033.main := by
 intro d a ha
 refine ⟨fun u => ⟨?_, ?_⟩, fun s => ?_⟩
 · rintro ⟨hu, ht, he⟩
   refine ⟨ht, fun i => u.2 i = a i * u.1, hu.1, fun i => ?_⟩
   by_cases hi : u.2 i = a i * u.1 <;> simp [vertex, hi]
   by_contra hn
   have h := (he (u.1, u.2 + Pi.single i 1) (u.1, u.2 - Pi.single i 1) ?_ ?_ ⟨add_nonneg hu.1 hu.1, fun j => by simp; ring⟩).2 i
   · simp at h; nlinarith
   all_goals refine ⟨hu.1, fun j => ?_⟩; have := hu.2 j; by_cases h : j = i <;> simp [h] at this ⊢ <;> omega
 · rintro ⟨ht, s, -, hu⟩
   simp [vertex] at hu
   refine ⟨⟨ht.le, fun i => ?_⟩, ht, fun p q hp hq hr => ⟨hp.1, fun i => ?_⟩⟩
   · rw [hu i]; cases s i <;> simp [mul_nonneg (ha i).le ht.le]
   · obtain ⟨h1, h2⟩ := hp.2 i
     obtain ⟨h3, h4⟩ := hq.2 i
     have h := hr.2 i
     simp at h
     rw [hu i] at h ⊢
     split_ifs at h ⊢ <;> nlinarith
 · let f : L d →+ (Fin d → ℤ) := AddMonoidHom.mk' (fun p i => if s i then a i * p.1 - p.2 i else p.2 i) fun p q => by ext; simp; split_ifs <;> ring
   let lift (t : ℤ) (y : Fin d → ℤ) : L d := (t, fun i => if s i then a i*t-y i else y i)
   have inv (t y) : f (lift t y) = y := by ext i; cases h : s i <;> simp [f,lift,h]
   refine ⟨f, fun p => ?_, fun y => ⟨_, inv 0 y⟩, fun y => ⟨?_, fun hy => ?_⟩⟩
   · simp [f, vertex, Prod.ext_iff, funext_iff, mul_comm]
     exact forall_congr' fun i => by split_ifs <;> omega
   · rintro ⟨p, hp, rfl⟩ i
     have := hp.2 i
     cases h : s i <;> simp [f, h] <;> omega
   · have ht : 0 ≤ ∑ j, y j := Finset.sum_nonneg fun j _ => hy j
     refine ⟨lift (∑ j, y j) y, ⟨ht, fun i => ?_⟩, inv _ y⟩
     have := Finset.single_le_sum (fun j _ => hy j) (Finset.mem_univ i)
     have := hy i
     have := le_mul_of_one_le_left ht (ha i)
     dsimp only [lift]
     split_ifs <;> omega
