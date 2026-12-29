import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import numpy as np
plt.rcParams.update({'font.family':'DejaVu Sans','font.size':9,'pdf.fonttype':42,'mathtext.fontset':'stix'})
fig,axs=plt.subplots(2,1,figsize=(6.1,1.75),sharex=True)
x=np.arange(1,17)
for a,v,color,lbl in [(axs[0],np.r_[np.ones(4)/4,np.zeros(12)],'#235789',r'$|p_j|$'),(axs[1],np.r_[np.zeros(4),np.ones(12)/4],'#b46631',r'$|q_j|$')]:
 a.bar(x,v,width=.72,color=color)
 a.set_ylim(0,.29);a.set_yticks([0,.25]);a.set_yticklabels(['0','1/4']);a.set_ylabel(lbl,rotation=0,labelpad=13)
 a.spines[['top','right']].set_visible(False);a.axvline(4.5,color='0.45',linestyle=':',linewidth=.7)
axs[1].set_xticks(x);axs[1].set_xlabel('Coordinate index $j$')
fig.tight_layout(pad=.35)
fig.savefig('support-decomposition.pdf',bbox_inches='tight')
