import OMAStatements.S_mse_4969667

-- Shift the offsets by B+1; the shifted family is admissible with witness t + p*(B+1) - (B+1),
-- since p divides p*(B+1); the converse takes B = 0.
theorem OMA.solution : type_of% @OMA.S_mse_4969667.main :=
  ⟨fun h s hs B =>
    let ⟨n, hn⟩ := h (s.image (· + (B+1))) fun p hp =>
      let ⟨t, ht⟩ := hs p hp
      ⟨t + p * (B+1) - (B+1), Finset.forall_mem_image.2 fun a ha hd => ht a ha <| by
        have := Nat.le_mul_of_pos_left (B+1) hp.pos
        convert Nat.dvd_sub hd ⟨B+1, rfl⟩ using 1
        omega⟩
    ⟨B+1+n, by omega, fun a ha => add_assoc a _ n ▸ Finset.forall_mem_image.1 hn ha⟩,
  fun h s hs => (h s hs 0).imp fun _ => And.right⟩
