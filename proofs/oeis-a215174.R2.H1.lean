import OMAReductions.R_oeis_a215174_R2

open Finset OMA.S_oeis_a215174

private def floorP (i : ℕ) : ℕ :=
  [2,13,17,29,37,41,53,61].getD i 0

private theorem nextFloor {i p : ℕ} (hi : i < 7) (hp : Nat.Prime p)
    (hs : p = 2 ∨ p % 4 = 1) (h5 : p ≠ 5) (lt : floorP i < p) :
    floorP (i+1) ≤ p := by
  by_cases hb : p < 61
  · have c : ∀ a : Fin 7, ∀ b : Fin 61,
        (b.val = 2 ∨ b.val % 4 = 1) → b.val ≠ 5 → floorP a.val < b.val →
        Nat.Prime b.val → floorP (a.val+1) ≤ b.val := by decide
    exact c ⟨i,hi⟩ ⟨p,hb⟩ hs h5 lt hp
  · exact le_trans ((by decide : ∀ a : Fin 7, floorP (a.val+1) ≤ 61) ⟨i,hi⟩) (by omega)

private theorem lower {m n : ℕ} (hn : m.primeFactors.card = n) (hu : n ≤ 8)
    (sp : ∀ p ∈ m.primeFactors, p = 2 ∨ p % 4 = 1) (bad : m % 10 ≠ 0) :
    (∏ i : Fin n, floorP i.val) ≤ m := by
  let f := m.primeFactors.orderEmbOfFin hn
  have mem : ∀ i, f i ∈ m.primeFactors := fun i => orderEmbOfFin_mem _ hn i
  have aux (i : ℕ) (h : i < n) : floorP i ≤ f ⟨i,h⟩ := by
    induction i with
    | zero => exact (Nat.mem_primeFactors.mp (mem ⟨0,h⟩)).1.two_le
    | succ i ih =>
      let a : Fin n := ⟨i,by omega⟩
      let b : Fin n := ⟨i+1,h⟩
      have hlt : f a < f b := f.strictMono (show a < b from Nat.lt_succ_self _)
      have ha := Nat.mem_primeFactors.mp (mem a)
      have hb := Nat.mem_primeFactors.mp (mem b)
      have h5 : f b ≠ 5 := by
        intro he
        have hprime := ha.1.two_le
        have hs := sp _ (mem a)
        have eq : f a = 2 := by omega
        exact bad (Nat.mod_eq_zero_of_dvd ((by decide : Nat.Coprime 2 5).mul_dvd_of_dvd_of_dvd
          (eq ▸ ha.2.1) (he ▸ hb.2.1)))
      exact nextFloor (by omega) hb.1 (sp _ (mem b)) h5 (lt_of_le_of_lt (ih a.isLt) hlt)
  have ss : univ.map f.toEmbedding ⊆ m.primeFactors := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact mem i
  have dv := (prod_dvd_prod_of_subset _ _ (fun x => x) ss).trans (Nat.prod_primeFactors_dvd m)
  rw [prod_map] at dv
  exact le_trans (prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => aux i.val i.isLt))
    (Nat.le_of_dvd (by omega) dv)

private theorem onePair {m p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hle : p ≤ q) (e : p^2+q^2=m)
    (only : ∀ a b : ℕ, a ≤ b → a.Prime → b.Prime → a^2+b^2=m → a=p) :
    IsA214723 m := by
  unfold IsA214723
  apply card_eq_one.mpr
  refine ⟨(p,q),?_⟩
  ext ⟨a,b⟩
  simp only [mem_filter,mem_product,mem_range,mem_singleton,Prod.mk.injEq]
  constructor
  · rintro ⟨_,l,u,v,x⟩
    have ha := only a b l u v x
    subst a
    exact ⟨rfl,by nlinarith⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨⟨by nlinarith,by nlinarith⟩,hle,hp,hq,e⟩

private theorem withThree {m q : ℕ} (hq : q.Prime) (l : 3 ≤ q)
    (e : 3^2+q^2=m) (r : m % 3 = 1) : IsA214723 m := by
  apply onePair Nat.prime_three hq l e
  intro a b hab ha hb he
  have ha2 := ha.two_le
  have hb2 := hb.two_le
  have hd : 3 ∣ a ∨ 3 ∣ b := by
    rw [← he,Nat.add_mod,pow_two,pow_two,Nat.mul_mod,Nat.mul_mod b] at r
    have c := (by decide : ∀ i j : Fin 3,
      (i.val*i.val%3 + j.val*j.val%3)%3 = 1 → i.val = 0 ∨ j.val = 0)
      ⟨a%3,by omega⟩ ⟨b%3,by omega⟩ r
    exact c.imp Nat.dvd_of_mod_eq_zero Nat.dvd_of_mod_eq_zero
  rcases hd with u|u
  · exact (ha.dvd_iff_eq (by decide : 3 ≠ 1)).mp u
  · have := (hb.dvd_iff_eq (by decide : 3 ≠ 1)).mp u
    have h3 : a ≤ 3 := by omega
    interval_cases a
    · have hq2 := hq.two_le
      have eq : q = 2 := by nlinarith
      omega
    · rfl

private theorem fifth : IsA214723 254930 := by
  apply onePair (by norm_num : Nat.Prime 263) (by norm_num : Nat.Prime 431) (by decide) (by decide)
  intro a b hab ha hb e
  have ha' : a < 358 := by nlinarith
  have eq : 254930 - a*a = b*b := by rw [← e, pow_two, pow_two, Nat.add_sub_cancel_left]
  have c : ∀ x : Fin 358,
      let y := Nat.sqrt (254930-x.val*x.val)
      x.val^2+y^2=254930 → x.val.Prime → y.Prime → x.val=263 := by decide +kernel
  have h := c ⟨a,ha'⟩
  dsimp only at h
  rw [eq, Nat.sqrt_eq] at h
  exact h e ha hb

theorem OMA.solution : OMA.R_oeis_a215174_R2.H1 := by
  intro m hlo hhi _ sp _ bad
  generalize he : m.primeFactors.card = n at hlo hhi ⊢
  have bound := lower he hhi sp bad
  interval_cases n
  · refine ⟨130,lt_of_lt_of_le (by decide) bound,?_,withThree (by norm_num : Nat.Prime 11) (by decide) (by decide) (by decide),by decide⟩
    have pe : 130 = ∏ a ∈ ({2,5,13} : Finset ℕ), a := by decide
    rw [pe, Nat.primeFactors_prod (by decide)]
    decide
  · refine ⟨7930,lt_of_lt_of_le (by decide) bound,?_,withThree (by norm_num : Nat.Prime 89) (by decide) (by decide) (by decide),by decide⟩
    have pe : 7930 = ∏ a ∈ ({2,5,13,61} : Finset ℕ), a := by decide
    rw [pe, Nat.primeFactors_prod (by decide)]
    decide
  · refine ⟨254930,lt_of_lt_of_le (by decide) bound,?_,fifth,by decide⟩
    have pe : 254930 = ∏ a ∈ ({2,5,13,37,53} : Finset ℕ), a := by decide
    rw [pe, Nat.primeFactors_prod (by decide)]
    decide
  · refine ⟨3352570,lt_of_lt_of_le (by decide) bound,?_,withThree (by norm_num : Nat.Prime 1831) (by decide) (by decide) (by decide),by decide⟩
    have pe : 3352570 = ∏ a ∈ ({2,5,13,17,37,41} : Finset ℕ), a := by decide
    rw [pe, Nat.primeFactors_prod (by decide)]
    decide
  · refine ⟨683351890,lt_of_lt_of_le (by decide) bound,?_,withThree (by norm_num : Nat.Prime 26141) (by decide) (by decide) (by decide),by decide⟩
    have pe : 683351890 = ∏ a ∈ ({2,5,13,17,37,61,137} : Finset ℕ), a := by decide
    rw [pe, Nat.primeFactors_prod (by decide)]
    decide
  · refine ⟨45139676530,lt_of_lt_of_le (by decide) bound,?_,withThree (by norm_num : Nat.Prime 212461) (by decide) (by decide) (by decide),by decide⟩
    have pe : 45139676530 = ∏ a ∈ ({2,5,13,17,29,53,97,137} : Finset ℕ), a := by decide
    rw [pe, Nat.primeFactors_prod (by decide)]
    decide
