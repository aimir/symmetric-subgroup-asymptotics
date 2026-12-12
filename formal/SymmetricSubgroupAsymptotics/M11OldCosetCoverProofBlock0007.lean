import SymmetricSubgroupAsymptotics.M11OldCosetCoverProofBlock0006

namespace SymmetricSubgroupAsymptotics.M11OldCosetCover
open FinitePresentationCosetLink
theorem link001792 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] := by
  exact reduce_endpoints link001791
theorem link001793 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, true),(1, true)] := by
  exact right link001792 [(1, true),(1, true)]
theorem link001794 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] := by
  exact reduce_endpoints link001793
theorem link001795 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false)] := by
  exact symm link001794
theorem link001796 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, true)] := by
  exact right link001795 [(1, true)]
theorem link001797 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false)] := by
  exact reduce_endpoints link001796
theorem link001798 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link001799 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, false)] := by
  exact right link001798 [(1, false)]
theorem link001800 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)] := by
  exact reduce_endpoints link001799
theorem link001801 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link001802 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, true)] := by
  exact right link001801 [(1, true)]
theorem link001803 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)] := by
  exact reduce_endpoints link001802
theorem link001804 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link001805 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, true)] := by
  exact right link001804 [(1, true)]
theorem link001806 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link001805
theorem link001807 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, true),(1, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] := by
  exact relator H generators [(1, true),(1, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] relation1
theorem link001808 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link001807
theorem link001809 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(1, true)] := by
  exact symm link001808
theorem link001810 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(1, true),(1, false),(1, false),(1, false),(1, false)] := by
  exact right link001809 [(1, false),(1, false),(1, false),(1, false)]
theorem link001811 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link001810
theorem link001812 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, true),(1, true)] := by
  exact right link001811 [(1, true),(1, true)]
theorem link001813 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] := by
  exact reduce_endpoints link001812
theorem link001814 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false)] := by
  exact symm link001813
theorem link001815 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, true)] := by
  exact right link001814 [(1, true)]
theorem link001816 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] := by
  exact reduce_endpoints link001815
theorem link001817 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link001818 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, false)] := by
  exact right link001817 [(1, false)]
theorem link001819 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true)] := by
  exact reduce_endpoints link001818
theorem link001820 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link001821 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, true)] := by
  exact right link001820 [(1, true)]
theorem link001822 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true)] := by
  exact reduce_endpoints link001821
theorem link001823 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link001824 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, true)] := by
  exact right link001823 [(1, true)]
theorem link001825 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] := by
  exact reduce_endpoints link001824
theorem link001826 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, true),(1, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] := by
  exact relator H generators [(1, true),(1, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] relation1
theorem link001827 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] := by
  exact reduce_endpoints link001826
theorem link001828 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(1, true)] := by
  exact symm link001827
theorem link001829 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(1, true),(1, false),(1, false),(1, false),(1, false)] := by
  exact right link001828 [(1, false),(1, false),(1, false),(1, false)]
theorem link001830 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] := by
  exact reduce_endpoints link001829
theorem link001831 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, true),(1, true)] := by
  exact right link001830 [(1, true),(1, true)]
theorem link001832 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true)] := by
  exact reduce_endpoints link001831
theorem link001833 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false)] := by
  exact symm link001832
theorem link001834 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, true)] := by
  exact right link001833 [(1, true)]
theorem link001835 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false)] := by
  exact reduce_endpoints link001834
theorem link001836 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(1, false)] := by
  exact right link001107 [(1, false)]
theorem link001837 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] := by
  exact reduce_endpoints link001836
theorem link001838 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, true)] := by
  exact right link001837 [(0, true)]
theorem link001839 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false)] := by
  exact trans link001838 link000437
theorem link001840 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, true)] := by
  exact right link001839 [(1, true)]
theorem link001841 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true)] := by
  exact reduce_endpoints link001840
theorem link001842 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true),(1, false),(0, true),(1, true),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(0, true)] := by
  exact right link001841 [(0, true)]
theorem link001843 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true),(1, false),(0, true),(1, true),(0, true)] [(1, true),(1, true),(0, true),(1, true)] := by
  exact trans link001842 link000100
theorem link001844 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, true),(1, false)] := by
  exact right link001843 [(1, false)]
theorem link001845 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] [(1, true),(1, true),(0, true)] := by
  exact reduce_endpoints link001844
theorem link001846 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true)] [(1, true),(1, true),(0, true),(0, true)] := by
  exact right link001845 [(0, true)]
theorem link001847 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true)] [(1, true),(1, true)] := by
  exact trans link001846 link000034
theorem link001848 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, true),(1, true),(1, false)] := by
  exact right link001847 [(1, false)]
theorem link001849 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, true)] := by
  exact reduce_endpoints link001848
theorem link001850 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)] [(1, true),(0, true)] := by
  exact right link001849 [(0, true)]
theorem link001851 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, true)] := by
  exact right link001850 [(1, true)]
theorem link001852 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true)] [(1, true),(0, true),(1, true),(0, true)] := by
  exact right link001851 [(0, true)]
theorem link001853 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true)] := by
  exact right link001852 [(1, true)]
theorem link001854 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)] := by
  exact right link001853 [(0, true)]
theorem link001855 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] := by
  exact right link001854 [(1, false)]
theorem link001856 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] := by
  exact right link001855 [(0, true)]
theorem link001857 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] := by
  exact right link001856 [(1, true)]
theorem link001858 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] := by
  exact relator H generators [(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] relation4
theorem link001859 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link001858
theorem link001860 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] := by
  exact symm link001859
theorem link001861 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, true),(0, false),(1, true),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, true),(0, false),(1, true),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false)] := by
  exact right link001860 [(1, true),(0, false),(1, true),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false)]
theorem link001862 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link001861
theorem link001863 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, true),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, true),(0, false),(1, true),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false)] := by
  exact right link001862 [(1, true),(0, false),(1, true),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false)]
theorem link001864 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, true),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] := by
  exact reduce_endpoints link001863
theorem link001865 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, true),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] := by
  exact right link001864 [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)]
theorem link001866 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] := by
  exact reduce_endpoints link001865
theorem link001867 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] := by
  exact trans link001866 link001857
theorem link001868 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, false)] := by
  exact symm link001867
theorem link001869 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, false),(0, true)] := by
  exact right link001868 [(0, true)]
theorem link001870 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false)] := by
  exact reduce_endpoints link001869
theorem link001871 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, false)] := by
  exact right link001832 [(1, false)]
theorem link001872 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true)] := by
  exact reduce_endpoints link001871
theorem link001873 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(0, false)] := by
  exact right link001872 [(0, false)]
theorem link001874 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] := by
  exact reduce_endpoints link001873
theorem link001875 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(1, false)] := by
  exact right link001874 [(1, false)]
theorem link001876 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] := by
  exact reduce_endpoints link001875
theorem link001877 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(0, false)] := by
  exact right link001876 [(0, false)]
theorem link001878 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false)] := by
  exact reduce_endpoints link001877
theorem link001879 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(1, true)] := by
  exact right link001878 [(1, true)]
theorem link001880 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true)] := by
  exact reduce_endpoints link001879
theorem link001881 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(0, false)] := by
  exact right link001880 [(0, false)]
theorem link001882 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false)] [(1, true),(1, true),(0, true),(1, true)] := by
  exact reduce_endpoints link001881
theorem link001883 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false)] [(1, true),(1, true),(0, true),(1, true),(1, false)] := by
  exact right link001882 [(1, false)]
theorem link001884 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false)] [(1, true),(1, true),(0, true)] := by
  exact reduce_endpoints link001883
theorem link001885 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(0, false)] := by
  exact right link001884 [(0, false)]
theorem link001886 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false)] [(1, true),(1, true)] := by
  exact reduce_endpoints link001885
theorem link001887 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false)] [(1, true),(1, true),(1, false)] := by
  exact right link001886 [(1, false)]
theorem link001888 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false)] [(1, true)] := by
  exact reduce_endpoints link001887
theorem link001889 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false)] [(1, true),(0, false)] := by
  exact right link001888 [(0, false)]
theorem link001890 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false)] [(1, true),(0, true)] := by
  exact trans link001889 link000030
theorem link001891 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false),(1, true)] [(1, true),(0, true),(1, true)] := by
  exact right link001890 [(1, true)]
theorem link001892 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false)] [(1, true),(0, true),(1, true),(0, false)] := by
  exact right link001891 [(0, false)]
theorem link001893 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false)] [(1, true),(0, true),(1, true),(0, true)] := by
  exact trans link001892 link000082
theorem link001894 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true)] := by
  exact right link001893 [(1, true)]
theorem link001895 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, false)] := by
  exact right link001894 [(0, false)]
theorem link001896 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, true),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true)] := by
  exact trans link001895 link000310
theorem link001897 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, true),(0, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false)] := by
  exact right link001896 [(1, false)]
theorem link001898 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, true),(0, false),(1, false),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, false)] := by
  exact right link001897 [(0, false)]
theorem link001899 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, true),(0, false),(1, false),(0, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] := by
  exact trans link001898 link000838
theorem link001900 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, true),(0, false),(1, false),(0, false),(1, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] := by
  exact right link001899 [(1, true)]
theorem link001901 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, true),(0, false),(1, false),(0, false),(1, true)] := by
  exact symm link001900
theorem link001902 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, true),(0, false),(1, false),(0, false),(1, true),(0, false)] := by
  exact right link001901 [(0, false)]
theorem link001903 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] := by
  exact relator H generators [(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] relation4
theorem link001904 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] := by
  exact symm link001903
theorem link001905 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, true),(0, false),(1, true),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, true),(0, false),(1, true),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false)] := by
  exact right link001904 [(1, true),(0, false),(1, true),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false)]
theorem link001906 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link001905
theorem link001907 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, true),(0, false),(1, false),(0, false),(1, true),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, true),(0, false),(1, true),(0, false),(1, false),(0, false),(1, true),(0, false)] := by
  exact right link001906 [(1, true),(0, false),(1, true),(0, false),(1, false),(0, false),(1, true),(0, false)]
theorem link001908 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, false),(0, false),(1, false),(0, false),(1, true),(0, false),(1, true),(0, false),(1, false),(0, false),(1, true),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false)] := by
  exact reduce_endpoints link001907
theorem link001909 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false)] := by
  exact trans link001902 link001908
theorem link001910 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, false)] := by
  exact symm link001909
theorem link001911 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, false),(0, true)] := by
  exact right link001910 [(0, true)]
theorem link001912 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)] [(1, true),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, true)] := by
  exact reduce_endpoints link001911
theorem link001913 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link001914 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, true)] := by
  exact right link001913 [(1, true)]
theorem link001915 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true)] := by
  exact reduce_endpoints link001914
theorem link001916 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link001917 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, true)] := by
  exact right link001916 [(1, true)]
theorem link001918 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link001917
theorem link001919 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, true),(1, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] := by
  exact relator H generators [(1, true),(1, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] relation1
theorem link001920 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link001919
theorem link001921 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(1, true),(1, true)] := by
  exact symm link001920
theorem link001922 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(1, true),(1, true),(1, false),(1, false),(1, false),(1, false)] := by
  exact right link001921 [(1, false),(1, false),(1, false),(1, false)]
theorem link001923 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link001922
theorem link001924 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, true),(1, true)] := by
  exact right link001923 [(1, true),(1, true)]
theorem link001925 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)] := by
  exact reduce_endpoints link001924
theorem link001926 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false)] := by
  exact symm link001925
theorem link001927 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false),(1, true)] := by
  exact right link001926 [(1, true)]
theorem link001928 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)] := by
  exact reduce_endpoints link001927
theorem link001929 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, true),(1, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] := by
  exact relator H generators [(1, true),(1, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] relation1
theorem link001930 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link001929
theorem link001931 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(1, true)] := by
  exact symm link001930
theorem link001932 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(1, true),(1, false),(1, false),(1, false),(1, false)] := by
  exact right link001931 [(1, false),(1, false),(1, false),(1, false)]
theorem link001933 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link001932
theorem link001934 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, true),(1, true)] := by
  exact right link001933 [(1, true),(1, true)]
theorem link001935 : Link H generators [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] := by
  exact reduce_endpoints link001934
theorem link001936 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link001937 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, false)] := by
  exact right link001936 [(1, false)]
theorem link001938 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true)] := by
  exact reduce_endpoints link001937
theorem link001939 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link001940 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, true)] := by
  exact right link001939 [(1, true)]
theorem link001941 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true)] := by
  exact reduce_endpoints link001940
theorem link001942 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link001943 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(1, false)] := by
  exact right link001942 [(1, false)]
theorem link001944 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] := by
  exact reduce_endpoints link001943
theorem link001945 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(1, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] := by
  exact relator H generators [(1, true),(1, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true)] relation1
theorem link001946 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(1, true),(1, true),(1, true),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, false),(1, false)] := by
  exact right link001945 [(1, false),(1, false)]
theorem link001947 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link001946
theorem link001948 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(1, true)] [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] := by
  exact trans link001947 link001593
theorem link001949 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(1, true)] := by
  exact symm link001948
theorem link001950 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(1, true),(1, false)] := by
  exact right link001949 [(1, false)]
theorem link001951 : Link H generators [(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(0, true),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true)] := by
  exact reduce_endpoints link001950
theorem link001952 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link001953 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, true)] := by
  exact right link001952 [(1, true)]
theorem link001954 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] := by
  exact reduce_endpoints link001953
theorem link001955 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, true),(1, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] := by
  exact relator H generators [(1, true),(1, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] relation1
theorem link001956 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] := by
  exact reduce_endpoints link001955
theorem link001957 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(1, true)] := by
  exact symm link001956
theorem link001958 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(1, true),(1, false),(1, false),(1, false),(1, false)] := by
  exact right link001957 [(1, false),(1, false),(1, false),(1, false)]
theorem link001959 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false)] := by
  exact reduce_endpoints link001958
theorem link001960 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, true),(1, true)] := by
  exact right link001959 [(1, true),(1, true)]
theorem link001961 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true)] := by
  exact reduce_endpoints link001960
theorem link001962 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false)] [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true)] := by
  exact trans link001961 link001518
theorem link001963 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false)] := by
  exact symm link001962
theorem link001964 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, true)] := by
  exact right link001963 [(1, true)]
theorem link001965 : Link H generators [(1, true),(0, true),(1, true),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false)] := by
  exact reduce_endpoints link001964
theorem link001966 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link001967 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(1, false)] := by
  exact right link001966 [(1, false)]
theorem link001968 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true)] := by
  exact reduce_endpoints link001967
theorem link001969 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link001970 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, true)] := by
  exact right link001969 [(1, true)]
theorem link001971 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true)] := by
  exact reduce_endpoints link001970
theorem link001972 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link001973 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, true)] := by
  exact right link001972 [(1, true)]
theorem link001974 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link001973
theorem link001975 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, true),(1, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] := by
  exact relator H generators [(1, true),(1, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] relation1
theorem link001976 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link001975
theorem link001977 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(1, true),(1, true)] := by
  exact symm link001976
theorem link001978 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(1, true),(1, true),(1, false),(1, false),(1, false),(1, false)] := by
  exact right link001977 [(1, false),(1, false),(1, false),(1, false)]
theorem link001979 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link001978
theorem link001980 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, true),(1, true)] := by
  exact right link001979 [(1, true),(1, true)]
theorem link001981 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)] := by
  exact reduce_endpoints link001980
theorem link001982 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false)] := by
  exact symm link001981
theorem link001983 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false),(1, true)] := by
  exact right link001982 [(1, true)]
theorem link001984 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)] := by
  exact reduce_endpoints link001983
theorem link001985 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link001986 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, false)] := by
  exact right link001985 [(1, false)]
theorem link001987 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)] := by
  exact reduce_endpoints link001986
theorem link001988 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link001989 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, true)] := by
  exact right link001988 [(1, true)]
theorem link001990 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true)] := by
  exact reduce_endpoints link001989
theorem link001991 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link001992 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(1, false)] := by
  exact right link001991 [(1, false)]
theorem link001993 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true)] := by
  exact reduce_endpoints link001992
theorem link001994 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link001995 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, true)] := by
  exact right link001994 [(1, true)]
theorem link001996 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link001995
theorem link001997 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, true),(1, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] := by
  exact relator H generators [(1, true),(1, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] relation1
theorem link001998 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link001997
theorem link001999 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(1, true)] := by
  exact symm link001998
theorem link002000 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true),(1, true),(1, false),(1, false),(1, false),(1, false)] := by
  exact right link001999 [(1, false),(1, false),(1, false),(1, false)]
theorem link002001 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link002000
theorem link002002 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, true),(1, true)] := by
  exact right link002001 [(1, true),(1, true)]
theorem link002003 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] := by
  exact reduce_endpoints link002002
theorem link002004 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false)] := by
  exact symm link002003
theorem link002005 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(1, false),(1, true)] := by
  exact right link002004 [(1, true)]
theorem link002006 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false)] := by
  exact reduce_endpoints link002005
theorem link002007 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link002008 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, true)] := by
  exact right link002007 [(1, true)]
theorem link002009 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true)] := by
  exact reduce_endpoints link002008
theorem link002010 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link002011 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, true)] := by
  exact right link002010 [(1, true)]
theorem link002012 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false)] := by
  exact reduce_endpoints link002011
theorem link002013 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, true),(1, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false)] := by
  exact relator H generators [(1, true),(1, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false)] relation1
theorem link002014 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false)] := by
  exact reduce_endpoints link002013
theorem link002015 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(1, true)] := by
  exact symm link002014
theorem link002016 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true),(1, true),(1, false),(1, false),(1, false),(1, false)] := by
  exact right link002015 [(1, false),(1, false),(1, false),(1, false)]
theorem link002017 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false)] := by
  exact reduce_endpoints link002016
theorem link002018 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, true),(1, true)] := by
  exact right link002017 [(1, true),(1, true)]
theorem link002019 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true)] := by
  exact reduce_endpoints link002018
theorem link002020 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false)] := by
  exact symm link002019
theorem link002021 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false),(1, false),(1, true)] := by
  exact right link002020 [(1, true)]
theorem link002022 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(1, false),(1, false)] := by
  exact reduce_endpoints link002021
theorem link002023 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link002024 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(1, false)] := by
  exact right link002023 [(1, false)]
theorem link002025 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)] := by
  exact reduce_endpoints link002024
theorem link002026 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link002027 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, true)] := by
  exact right link002026 [(1, true)]
theorem link002028 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true)] := by
  exact reduce_endpoints link002027
theorem link002029 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link002030 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, true)] := by
  exact right link002029 [(1, true)]
theorem link002031 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link002030
theorem link002032 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, true),(1, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false)] := by
  exact relator H generators [(1, true),(1, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false)] relation1
theorem link002033 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link002032
theorem link002034 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(1, true),(1, true)] := by
  exact symm link002033
theorem link002035 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(1, true),(1, true),(1, false),(1, false),(1, false),(1, false)] := by
  exact right link002034 [(1, false),(1, false),(1, false),(1, false)]
theorem link002036 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false)] := by
  exact reduce_endpoints link002035
theorem link002037 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false),(1, false),(1, false),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, true),(1, true)] := by
  exact right link002036 [(1, true),(1, true)]
theorem link002038 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true)] := by
  exact reduce_endpoints link002037
theorem link002039 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false)] := by
  exact symm link002038
theorem link002040 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false),(1, false),(1, true)] := by
  exact right link002039 [(1, true)]
theorem link002041 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(0, true),(1, false),(1, false)] := by
  exact reduce_endpoints link002040
theorem link002042 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true)] := by
  exact free H generators _ _ (by decide +kernel)
theorem link002043 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(0, false)] := by
  exact right link002042 [(0, false)]
theorem link002044 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] := by
  exact reduce_endpoints link002043
theorem link002045 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] := by
  exact relator H generators [(0, true),(0, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] relation0
theorem link002046 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(0, true)] := by
  exact symm link002045
theorem link002047 : Link H generators [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, false)] [(1, true),(1, true),(0, true),(1, false),(0, true),(1, false),(1, false),(0, true),(1, false),(1, false),(0, true),(1, true),(0, true),(0, true),(0, false)] := by
  exact right link002046 [(0, false)]

end SymmetricSubgroupAsymptotics.M11OldCosetCover
