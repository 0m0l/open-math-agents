import OMAStatements.S_arxiv_2503_11610
import Mathlib

namespace OMA_H_S
open OMA.S_arxiv_2503_11610

def neg' (u : ℤ × ℤ) : ℤ × ℤ := (-u.1, -u.2)

lemma det_shear (u v : ℤ × ℤ) : det2 u (shear u v) = det2 u v := by
  simp only [det2, shear]; ring

lemma shear_inj (u v w : ℤ × ℤ) (h : shear u v = shear u w) : v = w := by
  have hd : det2 u v = det2 u w := by rw [← det_shear u v, ← det_shear u w, h]
  simp only [shear, hd, Prod.mk.injEq] at h
  exact Prod.ext (by linarith [h.1]) (by linarith [h.2])

lemma shear_gcd (u v : ℤ × ℤ) (h : Int.gcd v.1 v.2 = 1) : Int.gcd (shear u v).1 (shear u v).2 = 1 := by
  rw [← Int.isCoprime_iff_gcd_eq_one] at h ⊢
  obtain ⟨a, b, hab⟩ := h
  simp only [shear]
  generalize hn : ((det2 u v).toNat : ℤ) = n
  by_cases hp : 0 ≤ det2 u v
  · have hn' : n = u.1 * v.2 - u.2 * v.1 := by
      rw [← hn, Int.toNat_of_nonneg hp]; rfl
    refine ⟨a - (a * u.1 + b * u.2) * (-u.2), b - (a * u.1 + b * u.2) * u.1, ?_⟩
    linear_combination hab + (a * u.1 + b * u.2) * hn'
  · have : n = 0 := by
      rw [← hn]; omega
    subst this
    exact ⟨a, b, by simpa using hab⟩

lemma ne_shear (u v w : ℤ × ℤ) (hv : det2 u v ≠ 0) (hw : det2 u w = 0) : shear u v ≠ w := by
  intro h
  apply hv
  rw [← det_shear, h, hw]

lemma det_ne (u v : ℤ × ℤ) (hu : Int.gcd u.1 u.2 = 1) (hv : Int.gcd v.1 v.2 = 1)
    (h1 : v ≠ u) (h2 : v ≠ (-u.1, -u.2)) : det2 u v ≠ 0 := by
  intro h
  rw [← Int.isCoprime_iff_gcd_eq_one] at hu hv
  obtain ⟨a, b, hab⟩ := hu
  obtain ⟨c, e, hce⟩ := hv
  unfold det2 at h
  set k := a * v.1 + b * v.2 with hk
  have e1 : v.1 = k * u.1 := by
    rw [hk]; linear_combination (-v.1) * hab + (-b) * h
  have e2 : v.2 = k * u.2 := by
    rw [hk]; linear_combination (-v.2) * hab + a * h
  have : k * (c * u.1 + e * u.2) = 1 := by
    linear_combination hce - c * e1 - e * e2
  rcases Int.eq_one_or_neg_one_of_mul_eq_one this with hk1 | hk1
  · apply h1; rw [hk1] at e1 e2; exact Prod.ext (by simpa using e1) (by simpa using e2)
  · apply h2; rw [hk1] at e1 e2; exact Prod.ext (by simpa using e1) (by simpa using e2)

lemma self_ne (u : ℤ × ℤ) (hu : Int.gcd u.1 u.2 = 1) : (-u.1, -u.2) ≠ u := by
  intro h
  simp only [Prod.ext_iff] at h
  have a : u.1 = 0 := by omega
  have b : u.2 = 0 := by omega
  rw [a, b] at hu
  simp at hu

lemma me_u (uj : ℤ × ℤ) (part d : ℕ) (x y : LogEntry) (h : mutateEntry uj part d x = some y) :
    (x.u = uj ∧ y.u = uj) ∨ (x.u = (-uj.1, -uj.2) ∧ y.u = x.u) ∨
    (x.u ≠ uj ∧ x.u ≠ (-uj.1, -uj.2) ∧ y.u = shear uj x.u) := by
  unfold mutateEntry at h
  split_ifs at h with h1 h2 h3 h4
  all_goals (try simp at h)
  all_goals (try (obtain ⟨_, rfl⟩ := h))
  all_goals (try subst h)
  all_goals simp_all

lemma nod (uj : ℤ × ℤ) (part d : ℕ) (hj : Int.gcd uj.1 uj.2 = 1) (S : List LogEntry)
    (hp : ∀ x ∈ S, Int.gcd x.u.1 x.u.2 = 1) (hn : (S.map (·.u)).Nodup) :
    ((S.filterMap (mutateEntry uj part d)).map (·.u)).Nodup := by
  unfold List.Nodup at *
  rw [List.pairwise_map] at *
  rw [List.pairwise_filterMap]
  refine hn.imp_of_mem ?_
  intro a b ha hb hab y hy z hz hyz
  have d0 : det2 uj uj = 0 := by unfold det2; ring
  have d1 : det2 uj (-uj.1, -uj.2) = 0 := by unfold det2; ring
  rcases me_u _ _ _ _ _ hy with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2, a3⟩ <;>
  rcases me_u _ _ _ _ _ hz with ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2, b3⟩
  · exact hab (a1.trans b1.symm)
  · rw [a2, b2, b1] at hyz; exact self_ne uj hj hyz.symm
  · rw [a2, b3] at hyz
    exact ne_shear uj _ _ (det_ne uj _ hj (hp b hb) b1 b2) d0 hyz.symm
  · rw [a2, b2, a1] at hyz; exact self_ne uj hj hyz
  · exact hab (a1.trans b1.symm)
  · rw [a2, a1, b3] at hyz
    exact ne_shear uj _ _ (det_ne uj _ hj (hp b hb) b1 b2) d1 hyz.symm
  · rw [a3, b2] at hyz
    exact ne_shear uj _ _ (det_ne uj _ hj (hp a ha) a1 a2) d0 hyz
  · rw [a3, b2, b1] at hyz
    exact ne_shear uj _ _ (det_ne uj _ hj (hp a ha) a1 a2) d1 hyz
  · rw [a3, b3] at hyz
    exact hab (shear_inj _ _ _ hyz)

lemma bal (f : ℤ × ℤ →+ ℤ) (uj : ℤ × ℤ) (hj : Int.gcd uj.1 uj.2 = 1) (part d : ℕ) (S : List LogEntry)
    (hp : ∀ x ∈ S, x.u = uj → part ∈ x.ν) :
    ((S.filterMap (mutateEntry uj part d)).map fun x => f (entryVec x)).sum =
      (S.map fun x => f (entryVec x)).sum
      + (((S.map fun x => (det2 uj (entryVec x)).toNat).sum : ℕ) : ℤ) * f uj
      - (((S.map (·.u)).count uj : ℕ) : ℤ) * (part * f uj)
      - (((S.map (·.u)).count (-uj.1, -uj.2) : ℕ) : ℤ) * (d * f uj) := by
  have sm : ∀ (n : ℕ) (u : ℤ × ℤ), f ((n:ℤ) * u.1, (n:ℤ) * u.2) = n * f u := by
    intro n u
    have : ((n:ℤ) * u.1, (n:ℤ) * u.2) = n • u := by
      ext <;> simp
    rw [this, map_nsmul]; simp
  have d0 : ∀ n : ℤ, det2 uj (n * uj.1, n * uj.2) = 0 := by intro n; unfold det2; ring
  have d1 : ∀ n : ℤ, det2 uj (n * -uj.1, n * -uj.2) = 0 := by intro n; unfold det2; ring
  have ng : f (-uj.1, -uj.2) = - f uj := by
    rw [← map_neg]; rfl
  induction S with
  | nil => simp
  | cons x S ih =>
    have ih := ih (fun y hy => hp y (List.mem_cons_of_mem _ hy))
    have hx := hp x (List.mem_cons_self ..)
    by_cases h1 : x.u = uj
    · have hm := hx h1
      have hs : x.ν.sum = part + (x.ν.erase part).sum := by
        conv_lhs => rw [← Multiset.cons_erase hm]
        rw [Multiset.sum_cons]
      have h2 : uj ≠ (-uj.1, -uj.2) := (self_ne uj hj).symm
      have ev : f (entryVec x) = (x.ν.sum : ℤ) * f uj := by rw [entryVec, h1, sm]
      have dv : (det2 uj (entryVec x)).toNat = 0 := by rw [entryVec, h1, d0]; rfl
      have c1 : ((x :: S).map (·.u)).count uj = (S.map (·.u)).count uj + 1 := by simp [h1]
      have c2 : ((x :: S).map (·.u)).count (-uj.1, -uj.2) = (S.map (·.u)).count (-uj.1, -uj.2) := by
        rw [List.map_cons, h1, List.count_cons_of_ne h2]
      rw [c1, c2]
      by_cases h3 : 0 < (x.ν.erase part).sum
      · have m : mutateEntry uj part d x = some ⟨uj, x.ν.erase part⟩ := by
          simp only [mutateEntry, if_pos h1, if_pos h3]
        have ev' : f (entryVec ⟨uj, x.ν.erase part⟩) = ((x.ν.erase part).sum : ℤ) * f uj := by
          rw [entryVec, sm]
        rw [List.filterMap_cons_some m]
        simp only [List.map_cons, List.sum_cons, ih, ev, ev', dv]
        rw [hs]; push_cast; ring
      · have m : mutateEntry uj part d x = none := by
          simp only [mutateEntry, if_pos h1, if_neg h3]
        rw [List.filterMap_cons_none m]
        simp only [List.map_cons, List.sum_cons, ih, ev, dv]
        have : x.ν.sum = part := by omega
        rw [this]; push_cast; ring
    · by_cases h2 : x.u = (-uj.1, -uj.2)
      · have m : mutateEntry uj part d x = some ⟨x.u, if 0 < d then d ::ₘ x.ν else x.ν⟩ := by
          simp only [mutateEntry, if_neg h1, if_pos h2]
        have hs : (if 0 < d then d ::ₘ x.ν else x.ν).sum = d + x.ν.sum := by
          split_ifs
          · simp
          · omega
        have ev : f (entryVec x) = (x.ν.sum : ℤ) * -f uj := by rw [entryVec, h2, sm, ng]
        have ev' : f (entryVec ⟨x.u, if 0 < d then d ::ₘ x.ν else x.ν⟩) = ((d + x.ν.sum : ℕ) : ℤ) * -f uj := by
          rw [entryVec]; simp only [hs]; rw [sm, h2, ng]
        have dv : (det2 uj (entryVec x)).toNat = 0 := by rw [entryVec, h2, d1]; rfl
        have c1 : ((x :: S).map (·.u)).count uj = (S.map (·.u)).count uj := by
          rw [List.map_cons, List.count_cons_of_ne h1]
        have c2 : ((x :: S).map (·.u)).count (-uj.1, -uj.2) = (S.map (·.u)).count (-uj.1, -uj.2) + 1 := by
          simp [h2]
        rw [c1, c2, List.filterMap_cons_some m]
        simp only [List.map_cons, List.sum_cons, ih, ev, ev', dv]
        push_cast; ring
      · have m : mutateEntry uj part d x = some ⟨shear uj x.u, x.ν⟩ := by
          simp only [mutateEntry, if_neg h1, if_neg h2]
        have dv : (det2 uj (entryVec x)).toNat = x.ν.sum * (det2 uj x.u).toNat := by
          have : det2 uj (entryVec x) = (x.ν.sum : ℤ) * det2 uj x.u := by
            unfold det2 entryVec; ring
          rw [this]
          rcases le_total 0 (det2 uj x.u) with h | h
          · rw [Int.toNat_mul (by positivity) h, Int.toNat_natCast]
          · rw [Int.toNat_of_nonpos h, Int.toNat_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) h), mul_zero]
        have ev' : f (entryVec ⟨shear uj x.u, x.ν⟩) = f (entryVec x) + ((x.ν.sum * (det2 uj x.u).toNat : ℕ) : ℤ) * f uj := by
          have : entryVec ⟨shear uj x.u, x.ν⟩ = entryVec x +
              (((x.ν.sum * (det2 uj x.u).toNat : ℕ) : ℤ) * uj.1, ((x.ν.sum * (det2 uj x.u).toNat : ℕ) : ℤ) * uj.2) := by
            unfold entryVec shear
            ext <;> simp only [Prod.fst_add, Prod.snd_add, Nat.cast_mul] <;> ring
          rw [this, map_add, sm]
        have c1 : ((x :: S).map (·.u)).count uj = (S.map (·.u)).count uj := by
          rw [List.map_cons, List.count_cons_of_ne h1]
        have c2 : ((x :: S).map (·.u)).count (-uj.1, -uj.2) = (S.map (·.u)).count (-uj.1, -uj.2) := by
          rw [List.map_cons, List.count_cons_of_ne h2]
        rw [c1, c2, List.filterMap_cons_some m]
        simp only [List.map_cons, List.sum_cons, ih, ev', dv]
        push_cast; ring

lemma valid (S : List LogEntry) (j : LogEntry) (part : ℕ)
    (hS : IsLogDatum S) (hj : j ∈ S) (hpart : part ∈ j.ν) (hle : part ≤ uHeight j.u S) :
    IsLogDatum (mutate S j part) := by
  obtain ⟨h1, h2, h3, h4⟩ := hS
  have gj := (h1 j hj).1
  have hp : ∀ x ∈ S, x.u = j.u → part ∈ x.ν := by
    intro x hx e
    have : x = j := List.inj_on_of_nodup_map h2 hx hj e
    rw [this]; exact hpart
  have c1 : (S.map (·.u)).count j.u = 1 :=
    List.count_eq_one_of_mem h2 (List.mem_map_of_mem hj)
  have gn : Int.gcd (-j.u.1) (-j.u.2) = 1 := by simpa using gj
  set d := uHeight j.u S - part with hd
  have ent : ∀ y ∈ S.filterMap (mutateEntry j.u part d),
      Int.gcd y.u.1 y.u.2 = 1 ∧ (∀ p ∈ y.ν, 0 < p) ∧ 0 < y.ν.sum := by
    intro y hy
    rw [List.mem_filterMap] at hy
    obtain ⟨x, hx, m⟩ := hy
    obtain ⟨gx, px, sx⟩ := h1 x hx
    unfold mutateEntry at m
    by_cases a : x.u = j.u
    · rw [if_pos a] at m
      dsimp only at m
      by_cases b : 0 < (x.ν.erase part).sum
      · rw [if_pos b, Option.some.injEq] at m
        subst m
        exact ⟨gj, fun p hp' => px p (Multiset.mem_of_mem_erase hp'), b⟩
      · rw [if_neg b] at m
        cases m
    · rw [if_neg a] at m
      by_cases c : x.u = (-j.u.1, -j.u.2)
      · rw [if_pos c, Option.some.injEq] at m
        subst m
        refine ⟨gx, ?_, ?_⟩
        · intro p hp'
          dsimp only at hp'
          split_ifs at hp' with e
          · rcases Multiset.mem_cons.1 hp' with rfl | q
            · exact e
            · exact px p q
          · exact px p hp'
        · dsimp only
          split_ifs
          · simp only [Multiset.sum_cons]; omega
          · exact sx
      · rw [if_neg c, Option.some.injEq] at m
        subst m
        exact ⟨shear_gcd _ _ gx, px, sx⟩
  have nd := nod j.u part d gj S (fun x hx => (h1 x hx).1) h2
  have F := bal (AddMonoidHom.fst ℤ ℤ) j.u gj part d S hp
  have G := bal (AddMonoidHom.snd ℤ ℤ) j.u gj part d S hp
  simp only [AddMonoidHom.coe_fst, AddMonoidHom.coe_snd] at F G
  rw [h3, c1] at F
  rw [h4, c1] at G
  have hh : (S.map fun x => (det2 j.u (entryVec x)).toNat).sum = part + d := by
    change uHeight j.u S = part + d
    omega
  rw [hh] at F G
  unfold mutate
  simp only [← hd]
  split_ifs with c
  · obtain ⟨dpos, c⟩ := c
    rw [List.all_eq_true] at c
    have nm : (-j.u.1, -j.u.2) ∉ S.map (·.u) := by
      intro h
      obtain ⟨x, hx, e⟩ := List.mem_map.1 h
      exact of_decide_eq_true (c x hx) e
    rw [List.count_eq_zero_of_not_mem nm] at F G
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · refine ⟨gn, ?_, by simpa using dpos⟩
        intro p hp'
        simp only [Multiset.mem_singleton] at hp'
        omega
      · exact ent y hy
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, nd⟩
      intro h
      obtain ⟨y, hy, e⟩ := List.mem_map.1 h
      obtain ⟨x, hx, m⟩ := List.mem_filterMap.1 hy
      rcases me_u _ _ _ _ _ m with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2, a3⟩
      · exact self_ne _ gj (e.symm.trans a2)
      · exact nm (List.mem_map.2 ⟨x, hx, a1⟩)
      · have d1 : det2 j.u (-j.u.1, -j.u.2) = 0 := by unfold det2; ring
        exact ne_shear j.u _ _ (det_ne _ _ gj (h1 x hx).1 a1 a2) d1 (a3.symm.trans e)
    · rw [List.map_cons, List.sum_cons, F]
      simp only [entryVec, Multiset.sum_singleton]
      push_cast; ring
    · rw [List.map_cons, List.sum_cons, G]
      simp only [entryVec, Multiset.sum_singleton]
      push_cast; ring
  · have key : ((S.map (·.u)).count (-j.u.1, -j.u.2) : ℤ) * d = d := by
      by_cases dpos : 0 < d
      · have : (-j.u.1, -j.u.2) ∈ S.map (·.u) := by
          by_contra nm
          apply c
          refine ⟨dpos, ?_⟩
          rw [List.all_eq_true]
          intro x hx
          exact decide_eq_true (fun e => nm (List.mem_map.2 ⟨x, hx, e⟩))
        rw [List.count_eq_one_of_mem h2 this]; simp
      · have : d = 0 := by omega
        simp [this]
    refine ⟨ent, nd, ?_, ?_⟩
    · rw [F]; push_cast; linear_combination (-j.u.1) * key
    · rw [G]; push_cast; linear_combination (-j.u.2) * key

lemma ld (S : List LogEntry) (a : ∀ x ∈ S, Int.gcd x.u.1 x.u.2 = 1 ∧ (∀ p ∈ x.ν, 0 < p) ∧ 0 < x.ν.sum)
    (b : (S.map (·.u)).Nodup) (c : (S.map fun x => (entryVec x).1).sum = 0)
    (d : (S.map fun x => (entryVec x).2).sum = 0) : IsLogDatum S := ⟨a, b, c, d⟩

end OMA_H_S

open OMA.S_arxiv_2503_11610 OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_arxiv_2503_11610.main := by
  refine ⟨fun S j part h _ hj hp hl => valid S j part h hj hp hl, ?_, ?_⟩
  · unfold tomDatum
    refine ZeroMutable.step _ ⟨(1,0), {2,1}⟩ 2 (ld _ (by decide) (by decide) (by decide) (by decide)) (by decide) (List.mem_cons_self ..) (by decide) (by decide) ?_
    change ZeroMutable [⟨(1,0), {1}⟩, ⟨(1,1), {1,1}⟩, ⟨(-3,-2), {1}⟩]
    refine ZeroMutable.step _ ⟨(1,1), {1,1}⟩ 1 (ld _ (by decide) (by decide) (by decide) (by decide)) (by decide) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (by decide) (by decide) ?_
    change ZeroMutable [⟨(1,0), {1}⟩, ⟨(1,1), {1}⟩, ⟨(-2,-1), {1}⟩]
    refine ZeroMutable.step _ ⟨(1,0), {1}⟩ 1 (ld _ (by decide) (by decide) (by decide) (by decide)) (by decide) (List.mem_cons_self ..) (by decide) (by decide) ?_
    change ZeroMutable [⟨(2,1), {1}⟩, ⟨(-2,-1), {1}⟩]
    exact ZeroMutable.rankOne (2,1) {1} (ld _ (by decide) (by decide) (by decide) (by decide))
  · unfold jerryDatum
    refine ZeroMutable.step _ ⟨(1,0), {1,1,1}⟩ 1 (ld _ (by decide) (by decide) (by decide) (by decide)) (by decide) (List.mem_cons_self ..) (by decide) (by decide) ?_
    change ZeroMutable [⟨(-1,0), {1}⟩, ⟨(1,0), {1,1}⟩, ⟨(1,1), {2}⟩, ⟨(-3,-2), {1}⟩]
    refine ZeroMutable.step _ ⟨(1,1), {2}⟩ 2 (ld _ (by decide) (by decide) (by decide) (by decide)) (by decide) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (by decide) (by decide) ?_
    change ZeroMutable [⟨(0,1), {1}⟩, ⟨(1,0), {1,1}⟩, ⟨(-2,-1), {1}⟩]
    refine ZeroMutable.step _ ⟨(1,0), {1,1}⟩ 1 (ld _ (by decide) (by decide) (by decide) (by decide)) (by decide) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (by decide) (by decide) ?_
    change ZeroMutable [⟨(1,1), {1}⟩, ⟨(1,0), {1}⟩, ⟨(-2,-1), {1}⟩]
    refine ZeroMutable.step _ ⟨(1,1), {1}⟩ 1 (ld _ (by decide) (by decide) (by decide) (by decide)) (by decide) (List.mem_cons_self ..) (by decide) (by decide) ?_
    change ZeroMutable [⟨(1,0), {1}⟩, ⟨(-1,0), {1}⟩]
    exact ZeroMutable.rankOne (1,0) {1} (ld _ (by decide) (by decide) (by decide) (by decide))
