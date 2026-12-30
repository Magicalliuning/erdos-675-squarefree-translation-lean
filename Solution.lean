module

public import Erdos675SquarefreeTranslation

@[expose] public section

namespace Erdos675

theorem erdos_675.variants.squarefree : HasTranslationProperty {m : ℕ | Squarefree m} :=
  Erdos675SquarefreeTranslation.squarefree_proof

end Erdos675
