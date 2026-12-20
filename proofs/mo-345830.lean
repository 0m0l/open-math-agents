import OMAStatements.S_mo_345830

namespace Sol

theorem len_one {G : Type} (L : List G) (o : G) (hn : L.Nodup) (hm : o ∈ L)
    (ha : ∀ b ∈ L, b = o) : L.length = 1 := by
  have h1 : L = List.replicate L.length o := List.eq_replicate_iff.mpr ⟨rfl, ha⟩
  have h2 : (List.replicate L.length o).Nodup := by
    rw [← h1]
    exact hn
  have h3 := List.nodup_replicate.mp h2
  have h4 := List.length_pos_of_mem hm
  omega

theorem pair_foldr {G D : Type} (l : List G) (o : G) (tr : G → D) (z : D)
    (add : D → D → D) (pair : D → Int) (hz : pair z = 0)
    (hadd : ∀ x y, pair (add x y) = pair x + pair y)
    (htr : ∀ g, tr g = tr o) (hto : pair (tr o) = 2) :
    pair ((l.map tr).foldr add z) = 2 * (l.length : Int) := by
  induction l with
  | nil =>
    have e : pair ((([] : List G).map tr).foldr add z) = 0 := hz
    have e2 : ([] : List G).length = 0 := rfl
    omega
  | cons a l ih =>
    have e : pair (((a :: l).map tr).foldr add z)
        = pair (tr a) + pair ((l.map tr).foldr add z) :=
      hadd (tr a) ((l.map tr).foldr add z)
    have e2 : (a :: l).length = l.length + 1 := rfl
    have e3 : pair (tr a) = 2 := (congrArg pair (htr a)).trans hto
    omega

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_345830.main := by
  intro G D Pic _ K o tr same _ pol z add pair degree square genus sections
    hoK hK hso hsame hpol hdeg hz hadd htr hto hsq hsec hgen
  have hd : degree = 1 := by
    rw [hdeg]
    refine Sol.len_one (K.filter (fun g => decide (same g))) o
      (hK.sublist List.filter_sublist) ?_ ?_
    · exact List.mem_filter.mpr ⟨hoK, decide_eq_true hso⟩
    · intro b hb
      have hb' := List.mem_filter.mp hb
      exact hpol b o (hsame b (of_decide_eq_true hb'.2))
  have hs : square = 2 * (K.length : Int) := by
    rw [hsq hd]
    exact Sol.pair_foldr K o tr z add pair hz hadd htr hto
  have hpos := List.length_pos_of_mem hoK
  refine ⟨hd, hs, ?_, ?_, ?_⟩ <;> omega
