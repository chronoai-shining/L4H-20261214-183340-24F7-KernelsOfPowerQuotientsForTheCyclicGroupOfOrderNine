import Target
import PowerQuotient

theorem wishpool_solution : wishpool_target_prop := by
  intro κ
  dsimp only
  intro hκ _ _ g
  exact PowerQuotient.kernel κ hκ g
