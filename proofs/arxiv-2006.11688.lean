import OMAStatements.S_arxiv_2006_11688

-- The square rename o specialize = specialize o rename holds as ring homs (ringHom_ext),
-- so after map_le_iff_le_comap and comap_comap the goal is comap_mono of le_comap_map.
open MvPolynomial OMA.S_arxiv_2006_11688 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2006_11688.main := by
  intro k A B D E _ _ _ _ _ I a b f g
  apply Ideal.map_mono
  rw [Ideal.map_le_iff_le_comap, Ideal.comap_comap, show f.comp (specialize a) = (specialize a).comp g by apply ringHom_ext <;> simp [f, g, specialize, keepWithoutZ]]
  exact Ideal.comap_mono Ideal.le_comap_map
