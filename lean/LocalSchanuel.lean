module
public import OAI.NumberTheory.Transcendence.Schanuel
public import LocalSchanuelInterface
public section
noncomputable section
namespace LocalSchanuel
theorem rank : CyclePilotSchanuelRank.SchanuelRank :=
  LocalSchanuelInterface.rank_of_published OAI.NumberTheory.Transcendence.schanuel
#print axioms rank
end LocalSchanuel
